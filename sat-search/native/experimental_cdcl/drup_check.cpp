#include "drup_check.hpp"
#include "synsat.hpp"

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <set>
#include <stdexcept>
#include <unordered_map>

namespace synsat {
namespace {

// Root-level unit propagation with two watched literals. Root assignments are
// permanent: a deleted clause's root consequences are still implied by the input.
class RupChecker {
public:
  static void normalize(std::vector<int>& clause) {
    std::sort(clause.begin(), clause.end());
    clause.erase(std::unique(clause.begin(), clause.end()), clause.end());
  }
  static std::uint64_t key(const std::vector<int>& sorted) {
    std::uint64_t h = 0x9E3779B97F4A7C15ULL ^ sorted.size();
    for (int literal : sorted) {
      h ^= static_cast<std::uint64_t>(static_cast<std::uint32_t>(literal)) + 0x9E3779B97F4A7C15ULL +
           (h << 6) + (h >> 2);
      h *= 0xBF58476D1CE4E5B9ULL;
    }
    return h ^ (h >> 31);
  }

  void add(std::vector<int> clause) {
    if (root_conflict_) return;
    normalize(clause);
    const std::uint64_t clause_key = key(clause);
    std::vector<int> open;
    for (int literal : clause) {
      grow(literal);
      if (std::binary_search(clause.begin(), clause.end(), -literal)) return;  // tautology
      const int v = value(literal);
      if (v > 0) return;  // satisfied at the root forever
      if (v == 0) open.push_back(literal);
    }
    if (open.empty()) {
      root_conflict_ = true;
      return;
    }
    if (open.size() == 1) {
      assign(open[0]);
      if (!propagate()) root_conflict_ = true;
      return;
    }
    const int id = static_cast<int>(clauses_.size());
    watches_[index(open[0])].push_back(id);
    watches_[index(open[1])].push_back(id);
    clauses_.push_back(std::move(open));
    deleted_.push_back(0);
    by_key_[clause_key].push_back(id);
  }

  // Drops the most recent live stored copy; false if none is stored (the
  // clause was satisfied or unit at the root when added, or never added).
  bool remove(std::vector<int> clause) {
    normalize(clause);
    const auto found = by_key_.find(key(clause));
    if (found == by_key_.end()) return false;
    std::vector<int>& ids = found->second;
    const auto id = static_cast<std::size_t>(ids.back());
    ids.pop_back();
    if (ids.empty()) by_key_.erase(found);
    // Keep the numeric slot for stale watch IDs. Propagation checks this
    // flag before touching the clause, so its literal allocation can go now.
    deleted_[id] = 1;
    std::vector<int>{}.swap(clauses_[id]);
    return true;
  }

  // RUP test: the negated clause propagates to a conflict.
  bool implied(const std::vector<int>& clause) {
    if (root_conflict_) return true;
    if (clause.empty()) return false;  // root propagation is already at a fixpoint
    for (int literal : clause) {
      grow(literal);
      if (value(literal) > 0) return true;
    }
    const std::size_t mark = trail_.size();
    bool conflict = false;
    for (int literal : clause) {
      const int v = value(literal);
      if (v > 0) {
        // An earlier negated literal in this same clause is its complement.
        conflict = true;
        break;
      }
      if (v == 0) assign(-literal);
    }
    if (!conflict) conflict = !propagate();
    while (trail_.size() > mark) {
      values_[static_cast<std::size_t>(std::abs(trail_.back()))] = 0;
      trail_.pop_back();
    }
    head_ = mark;
    return conflict;
  }

  bool root_conflict() const { return root_conflict_; }

private:
  static std::size_t index(int literal) {
    return 2 * static_cast<std::size_t>(std::abs(literal)) + (literal < 0 ? 1 : 0);
  }
  void grow(int literal) {
    const std::size_t v = static_cast<std::size_t>(std::abs(literal));
    if (v >= values_.size()) {
      values_.resize(v + 1, 0);
      watches_.resize(2 * (v + 1));
    }
  }
  int value(int literal) const {
    const std::int8_t v = values_[static_cast<std::size_t>(std::abs(literal))];
    return literal > 0 ? v : -v;
  }
  void assign(int literal) {
    values_[static_cast<std::size_t>(std::abs(literal))] = literal > 0 ? 1 : -1;
    trail_.push_back(literal);
  }
  bool propagate() {
    while (head_ < trail_.size()) {
      const int falsified = -trail_[head_++];
      std::vector<int>& list = watches_[index(falsified)];
      std::size_t keep = 0;
      for (std::size_t i = 0; i < list.size(); ++i) {
        const int id = list[i];
        if (deleted_[static_cast<std::size_t>(id)]) continue;
        std::vector<int>& c = clauses_[static_cast<std::size_t>(id)];
        if (c[0] == falsified) std::swap(c[0], c[1]);
        if (value(c[0]) > 0) {
          list[keep++] = id;
          continue;
        }
        bool moved = false;
        for (std::size_t k = 2; k < c.size(); ++k) {
          if (value(c[k]) >= 0) {
            std::swap(c[1], c[k]);
            watches_[index(c[1])].push_back(id);
            moved = true;
            break;
          }
        }
        if (moved) continue;
        list[keep++] = id;
        if (value(c[0]) < 0) {
          for (std::size_t j = i + 1; j < list.size(); ++j) list[keep++] = list[j];
          list.resize(keep);
          return false;
        }
        assign(c[0]);
      }
      list.resize(keep);
    }
    return true;
  }

  std::vector<std::vector<int>> clauses_;
  std::vector<std::uint8_t> deleted_;
  std::unordered_map<std::uint64_t, std::vector<int>> by_key_;
  std::vector<std::vector<int>> watches_;
  std::vector<std::int8_t> values_;
  std::vector<int> trail_;
  std::size_t head_ = 0;
  bool root_conflict_ = false;
};

// Parses whitespace-separated integers into zero-terminated clauses. Lines
// starting with 'c' or 'p' are skipped; a line starting with 'd' is a deletion.
template <typename Visit>
void parse_clauses(const std::string& text, Visit visit) {
  std::size_t position = 0;
  std::vector<int> clause;
  bool deletion = false;
  bool line_start = true;
  while (position < text.size()) {
    const char ch = text[position];
    if (ch == '\n' || ch == '\r') {
      line_start = true;
      ++position;
      continue;
    }
    if (ch == ' ' || ch == '\t') {
      ++position;
      continue;
    }
    if (line_start && clause.empty() && (ch == 'c' || ch == 'p')) {
      while (position < text.size() && text[position] != '\n') ++position;
      continue;
    }
    if (line_start && clause.empty() && ch == 'd') {
      deletion = true;
      ++position;
      line_start = false;
      continue;
    }
    line_start = false;
    char* end = nullptr;
    const long long literal = std::strtoll(text.c_str() + position, &end, 10);
    if (end == text.c_str() + position)
      throw std::invalid_argument("unexpected character in clause text");
    if (literal > 2147483647LL || literal < -2147483647LL)
      throw std::invalid_argument("literal out of range");
    position = static_cast<std::size_t>(end - text.c_str());
    if (literal == 0) {
      visit(clause, deletion);
      clause.clear();
      deletion = false;
    } else {
      clause.push_back(static_cast<int>(literal));
    }
  }
  if (!clause.empty()) throw std::invalid_argument("clause text ends without a terminating 0");
}

}  // namespace

std::vector<std::vector<int>> read_dimacs(const std::string& text) {
  std::vector<std::vector<int>> clauses;
  parse_clauses(text, [&](const std::vector<int>& clause, bool deletion) {
    if (deletion) throw std::invalid_argument("deletion line in a CNF");
    clauses.push_back(clause);
  });
  return clauses;
}

namespace {

class DrupReplay {
public:
  explicit DrupReplay(const std::vector<std::vector<int>>& cnf) {
    for (const auto& clause : cnf) checker_.add(clause);
    result.ok = true;
  }

  bool step(const std::vector<int>& clause, bool deletion) {
    if (!result.ok) return false;
    if (deletion) {
      if (checker_.remove(clause)) ++result.deletions;
      return false;
    }
    ++result.lemmas;
    if (!(clause.empty() ? checker_.root_conflict() : checker_.implied(clause))) {
      result.ok = false;
      result.failed_lemma = result.lemmas;
      result.message = clause.empty() ? "empty clause is not RUP" : "lemma is not RUP";
      return false;
    }
    if (clause.empty()) result.refuted = true;
    else checker_.add(clause);
    return true;
  }

  DrupCheckResult result;

private:
  RupChecker checker_;
};

}  // namespace

DrupCheckResult check_drup(const std::vector<std::vector<int>>& cnf, const std::string& proof) {
  DrupReplay replay(cnf);
  try {
    parse_clauses(proof, [&](const std::vector<int>& clause, bool deletion) {
      replay.step(clause, deletion);
    });
  } catch (const std::exception& error) {
    replay.result.ok = false;
    replay.result.message = error.what();
  }
  return replay.result;
}

DrupCheckResult check_drup_steps(const std::vector<std::vector<int>>& cnf,
                                const std::vector<DrupStep>& steps,
                                const std::vector<std::vector<int>>& required_clauses) {
  std::set<std::vector<int>> missing;
  std::set<std::size_t> required_widths;
  for (auto clause : required_clauses) {
    RupChecker::normalize(clause);
    required_widths.insert(clause.size());
    missing.insert(std::move(clause));
  }
  DrupReplay replay(cnf);
  for (const auto& step : steps) {
    if (replay.step(step.literals, step.deletion) && !missing.empty() &&
        required_widths.count(step.literals.size())) {
      auto clause = step.literals;
      RupChecker::normalize(clause);
      missing.erase(clause);
    }
    if (!replay.result.ok) break;
  }
  if (replay.result.ok && !replay.result.refuted && !missing.empty()) {
    replay.result.ok = false;
    replay.result.message = "proof is missing a required cube exclusion";
  }
  return replay.result;
}

}  // namespace synsat
