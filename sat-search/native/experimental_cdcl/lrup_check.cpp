#include "lrup_check.hpp"

#include <algorithm>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <istream>
#include <limits>
#include <set>
#include <string_view>
#include <unordered_map>

namespace synsat {
namespace {

using ClauseId = std::uint64_t;

std::string_view token(std::string_view& fields) {
  const auto start = fields.find_first_not_of(" \t\r");
  if (start == std::string_view::npos) {
    fields = {};
    return {};
  }
  fields.remove_prefix(start);
  const auto end = fields.find_first_of(" \t\r");
  const auto word = fields.substr(0, end);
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

bool valid_literal(int literal) {
  return literal != 0 && literal != std::numeric_limits<int>::min();
}

void remove_duplicates(std::vector<int>& clause) {
  std::sort(clause.begin(), clause.end());
  clause.erase(std::unique(clause.begin(), clause.end()), clause.end());
}

}  // namespace

LrupCheckResult check_lrup(const std::vector<std::vector<int>>& cnf, std::istream& proof,
                          const std::vector<std::vector<int>>& required) {
  LrupCheckResult result;
  std::size_t line_number = 0;
  const auto fail = [&](const char* message) {
    result.failed_line = line_number;
    result.message = message;
    return result;
  };
  std::unordered_map<ClauseId, std::vector<int>> clauses;
  clauses.reserve(cnf.size());
  ClauseId last_id = 0;
  for (const auto& clause : cnf) {
    if (!std::all_of(clause.begin(), clause.end(), valid_literal))
      return fail("invalid CNF literal");
    auto& stored = clauses.emplace(++last_id, clause).first->second;
    remove_duplicates(stored);
  }
  std::unordered_map<int, bool> values;
  std::set<std::vector<int>> missing;
  for (auto clause : required) {
    remove_duplicates(clause);
    missing.insert(std::move(clause));
  }
  std::string line;
  while (std::getline(proof, line)) {
    ++line_number;
    std::string_view fields(line);
    auto word = token(fields);
    if (word.empty() || word == "c") continue;
    if (result.refuted) return fail("unexpected step after the empty clause");
    ClauseId id = 0;
    if (!parse_integer(word, id)) return fail("invalid step ID");
    word = token(fields);
    if (word == "d") {
      if (id != last_id) return fail("deletion is not anchored at the latest clause");
      while (true) {
        ClauseId deleted = 0;
        if (!parse_integer(token(fields), deleted)) return fail("invalid deletion ID");
        if (deleted == 0) break;
        if (clauses.erase(deleted) != 1) return fail("deletion refers to a missing clause");
        ++result.deletions;
      }
      if (!token(fields).empty()) return fail("unexpected field after deletion");
      continue;
    }
    if (id <= last_id) return fail("addition IDs must increase");
    ++result.lemmas;
    std::vector<int> lemma;
    values.clear();
    bool conflict = false;
    while (true) {
      int literal = 0;
      if (!parse_integer(word, literal)) return fail("invalid lemma literal");
      if (literal == 0) break;
      if (!valid_literal(literal)) return fail("invalid lemma literal");
      const auto assignment = values.emplace(std::abs(literal), literal < 0);
      if (!assignment.second && assignment.first->second != (literal < 0))
        conflict = true;
      lemma.push_back(literal);
      word = token(fields);
    }
    while (true) {
      ClauseId hint = 0;
      if (!parse_integer(token(fields), hint)) return fail("expected a positive hint ID or 0");
      if (hint == 0) break;
      if (conflict) return fail("unexpected hint after conflict");
      const auto clause = clauses.find(hint);
      if (clause == clauses.end()) return fail("hint refers to a missing clause");
      int unit = 0;
      for (int literal : clause->second) {
        const auto value = values.find(std::abs(literal));
        if (value == values.end()) {
          if (unit != 0) return fail("hint has multiple unassigned literals");
          unit = literal;
        } else if (value->second == (literal > 0)) {
          return fail("hint is already satisfied");
        }
      }
      if (unit != 0) values.emplace(std::abs(unit), unit > 0);
      else conflict = true;
    }
    if (!conflict) return fail("hint chain does not reach a conflict");
    if (!token(fields).empty()) return fail("unexpected field after hints");
    last_id = id;
    if (lemma.empty()) result.refuted = true;
    else {
      remove_duplicates(lemma);
      if (!missing.empty()) missing.erase(lemma);
      clauses.emplace(id, std::move(lemma));
    }
  }
  if (proof.bad() || !proof.eof()) return fail("cannot read proof");
  if (!result.refuted && !missing.empty()) return fail("proof is missing a required exclusion");
  result.ok = true;
  if (!result.refuted) result.message = "empty clause was not derived";
  return result;
}

}  // namespace synsat
