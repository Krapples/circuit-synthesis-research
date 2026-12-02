#include "lrup_check.hpp"

#include <algorithm>
#include <charconv>
#include <cstdlib>
#include <istream>
#include <limits>
#include <optional>
#include <ostream>
#include <set>
#include <string_view>
#include <unordered_map>
#include <utility>

namespace synsat {
namespace {

using ClauseId = std::uint64_t;

ClauseId clause_id(std::size_t originals, LrupReference ref) {
  // Relative learned IDs stay stable as CEGAR appends original clauses.
  if (ref >= 0) return static_cast<ClauseId>(ref);
  return originals + static_cast<ClauseId>(-(ref + 1)) + 1;
}

std::string_view token(std::string_view& fields) {
  const auto start = fields.find_first_not_of(" \t\r");
  if (start == std::string_view::npos) {
    fields = {};
    return {};
  }
  fields.remove_prefix(start);
  const auto word = fields.substr(0, fields.find_first_of(" \t\r"));
  fields.remove_prefix(word.size());
  return word;
}

template<class Integer>
bool parse_integer(std::string_view word, Integer& value) {
  if (word.empty()) return false;
  const auto end = word.data() + word.size();
  const auto parsed = std::from_chars(word.data(), end, value);
  return parsed.ec == std::errc{} && parsed.ptr == end;
}

template<class Integer>
void append_integer(std::string& text, Integer value) {
  char buffer[32];
  const auto result = std::to_chars(buffer, buffer + sizeof(buffer), value);
  text.append(buffer, result.ptr);
  text.push_back(' ');
}

bool valid_literal(int literal) {
  return literal != 0 && literal != std::numeric_limits<int>::min();
}

void remove_duplicates(std::vector<int>& clause) {
  std::sort(clause.begin(), clause.end());
  clause.erase(std::unique(clause.begin(), clause.end()), clause.end());
}

class Assignments {
public:
  void start() {
    if (stamp_ == std::numeric_limits<int>::max()) {
      std::fill(dense_.begin(), dense_.end(), 0);
      stamp_ = 0;
    }
    ++stamp_;
    sparse_.clear();
  }

  int value(int variable) const {
    if (static_cast<std::size_t>(variable) < dense_.size()) {
      const int value = dense_[variable];
      return value == stamp_ ? 1 : (value == -stamp_ ? -1 : 0);
    }
    if (variable < kDenseLimit) return 0;
    const auto found = sparse_.find(variable);
    return found == sparse_.end() ? 0 : found->second;
  }

  void assign(int variable, int value) {
    if (variable < kDenseLimit) {
      if (static_cast<std::size_t>(variable) >= dense_.size())
        dense_.resize(static_cast<std::size_t>(variable) + 1);
      dense_[variable] = value * stamp_;
    } else {
      sparse_.emplace(variable, value);
    }
  }

private:
  // Native traces have compact variables; preserve support for sparse DIMACS
  // numbering without allocating memory for an arbitrary literal magnitude.
  static constexpr int kDenseLimit = 1 << 20;
  std::vector<int> dense_;
  std::unordered_map<int, int> sparse_;
  int stamp_ = 0;
};

class Replay {
public:
  Replay(const std::vector<std::vector<int>>& cnf,
         const std::vector<std::vector<int>>& required) {
    dense_.reserve(cnf.size() + 1);
    for (auto clause : required) {
      remove_duplicates(clause);
      missing_.insert(std::move(clause));
    }
    for (auto clause : cnf) {
      if (!std::all_of(clause.begin(), clause.end(), valid_literal)) {
        fail("invalid CNF literal");
        return;
      }
      remove_duplicates(clause);
      dense_.emplace_back(std::move(clause));
      ++last_id;
    }
  }

  bool fail(const char* message) {
    result.failed_line = line;
    result.message = message;
    return false;
  }

  bool erase(ClauseId id) {
    if (id != 0 && id <= dense_.size() && dense_[id - 1]) {
      dense_[id - 1].reset();
    } else if (sparse_.erase(id) != 1) {
      return fail("deletion refers to a missing clause");
    }
    ++result.deletions;
    return true;
  }

  bool add(ClauseId id, std::vector<int> lemma, const std::vector<ClauseId>& hints) {
    if (id <= last_id) return fail("addition IDs must increase");
    ++result.lemmas;
    values_.start();
    bool conflict = false;
    for (int literal : lemma) {
      if (!valid_literal(literal)) return fail("invalid lemma literal");
      const int variable = std::abs(literal);
      const int sign = literal > 0 ? -1 : 1;
      const int old = values_.value(variable);
      if (old == 0) values_.assign(variable, sign);
      else if (old != sign) conflict = true;
    }
    for (const auto hint : hints) {
      if (conflict) return fail("unexpected hint after conflict");
      const auto* clause = lookup(hint);
      if (!clause) return fail("hint refers to a missing clause");
      int unit = 0;
      for (int literal : *clause) {
        const int value = values_.value(std::abs(literal));
        if (value == 0) {
          if (unit != 0) return fail("hint has multiple unassigned literals");
          unit = literal;
        } else if ((value > 0) == (literal > 0)) {
          return fail("hint is already satisfied");
        }
      }
      if (unit != 0) values_.assign(std::abs(unit), unit > 0 ? 1 : -1);
      else conflict = true;
    }
    if (!conflict) return fail("hint chain does not reach a conflict");
    last_id = id;
    if (lemma.empty()) {
      result.refuted = true;
    } else {
      remove_duplicates(lemma);
      if (!missing_.empty()) missing_.erase(lemma);
      if (id == dense_.size() + 1) dense_.emplace_back(std::move(lemma));
      else sparse_.emplace(id, std::move(lemma));
    }
    return true;
  }

  LrupCheckResult finish() {
    if (!result.refuted && !missing_.empty()) fail("proof is missing a required exclusion");
    else result.ok = true;
    if (result.ok && !result.refuted) result.message = "empty clause was not derived";
    return std::move(result);
  }

  LrupCheckResult result;
  ClauseId last_id = 0;
  std::size_t line = 0;

private:
  const std::vector<int>* lookup(ClauseId id) const {
    if (id == 0) return nullptr;
    if (id <= dense_.size()) {
      const auto& slot = dense_[id - 1];
      return slot ? &*slot : nullptr;
    }
    const auto found = sparse_.find(id);
    return found == sparse_.end() ? nullptr : &found->second;
  }

  std::vector<std::optional<std::vector<int>>> dense_;
  std::unordered_map<ClauseId, std::vector<int>> sparse_;
  std::set<std::vector<int>> missing_;
  Assignments values_;
};

}  // namespace

void write_lrup_steps(std::ostream& output, std::size_t input_clauses,
                      const std::vector<LrupStep>& steps) {
  ClauseId last_id = input_clauses;
  std::string buffer;
  constexpr std::size_t kBufferBytes = 65536;
  buffer.reserve(kBufferBytes);
  for (const auto& step : steps) {
    if (step.deletion != 0) {
      append_integer(buffer, last_id);
      buffer += "d ";
      append_integer(buffer, clause_id(input_clauses, step.deletion));
    } else {
      append_integer(buffer, ++last_id);
      for (int literal : step.literals) append_integer(buffer, literal);
      buffer += "0 ";
      for (auto hint : step.hints) append_integer(buffer, clause_id(input_clauses, hint));
    }
    buffer += "0\n";
    if (buffer.size() >= kBufferBytes) {
      output.write(buffer.data(), static_cast<std::streamsize>(buffer.size()));
      buffer.clear();
    }
  }
  output.write(buffer.data(), static_cast<std::streamsize>(buffer.size()));
}

LrupCheckResult check_lrup(const std::vector<std::vector<int>>& cnf, std::istream& proof,
                          const std::vector<std::vector<int>>& required) {
  Replay replay(cnf, required);
  if (!replay.result.message.empty()) return replay.result;
  std::string line;
  std::vector<ClauseId> hints;
  while (std::getline(proof, line)) {
    ++replay.line;
    std::string_view fields(line);
    auto word = token(fields);
    if (word.empty() || word == "c") continue;
    const char* error = nullptr;
    ClauseId id = 0;
    if (replay.result.refuted) error = "unexpected step after the empty clause";
    else if (!parse_integer(word, id)) error = "invalid step ID";
    if (error) {
      replay.fail(error);
      return replay.result;
    }
    word = token(fields);
    if (word == "d") {
      if (id != replay.last_id) error = "deletion is not anchored at the latest clause";
      while (!error) {
        ClauseId deleted = 0;
        if (!parse_integer(token(fields), deleted)) error = "invalid deletion ID";
        else if (deleted == 0) break;
        else if (!replay.erase(deleted)) return replay.result;
      }
    } else {
      std::vector<int> lemma;
      while (true) {
        int literal = 0;
        if (!parse_integer(word, literal)) { error = "invalid lemma literal"; break; }
        if (literal == 0) break;
        lemma.push_back(literal);
        word = token(fields);
      }
      hints.clear();
      while (!error) {
        ClauseId hint = 0;
        if (!parse_integer(token(fields), hint)) error = "expected a positive hint ID or 0";
        else if (hint == 0) break;
        else hints.push_back(hint);
      }
      if (!error && !replay.add(id, std::move(lemma), hints)) return replay.result;
    }
    if (!error && !token(fields).empty()) error = "unexpected field after proof step";
    if (error) {
      replay.fail(error);
      return replay.result;
    }
  }
  if (proof.bad() || !proof.eof()) {
    replay.fail("cannot read proof");
    return replay.result;
  }
  return replay.finish();
}

LrupCheckResult check_lrup_steps(const std::vector<std::vector<int>>& cnf,
                                const std::vector<LrupStep>& proof,
                                const std::vector<std::vector<int>>& required) {
  Replay replay(cnf, required);
  if (!replay.result.message.empty()) return replay.result;
  std::vector<ClauseId> hints;
  for (const auto& step : proof) {
    ++replay.line;
    if (replay.result.refuted) {
      replay.fail("unexpected step after the empty clause");
      return replay.result;
    }
    if (step.deletion != 0) {
      if (!step.literals.empty() || !step.hints.empty()) {
        replay.fail("deletion carries unexpected data");
        return replay.result;
      }
      if (!replay.erase(clause_id(cnf.size(), step.deletion))) return replay.result;
    } else {
      hints.clear();
      for (auto hint : step.hints) hints.push_back(clause_id(cnf.size(), hint));
      if (!replay.add(replay.last_id + 1, step.literals, hints)) return replay.result;
    }
  }
  return replay.finish();
}

}  // namespace synsat
