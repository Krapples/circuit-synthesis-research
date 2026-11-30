#include "math_certificate.hpp"

#include <algorithm>
#include <array>
#include <charconv>
#include <istream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace synsat {
namespace {

using Word = std::uint64_t;

bool equal(MathTarget a, MathTarget b) {
  return a.inputs == b.inputs && a.truth == b.truth && a.care == b.care;
}

bool agrees(MathTarget t, Word signal) {
  return (signal & t.care) == t.truth;
}

bool constant(MathTarget t) {
  return t.truth == 0 || t.truth == t.care;
}

bool zero_gate(MathTarget t) {
  if (constant(t)) return true;
  for (int i = 0; i < t.inputs; ++i) {
    Word column = 0;
    for (int row = 0; row < (1 << t.inputs); ++row)
      if (row & (1 << i)) column |= Word{1} << row;
    if (agrees(t, column) || agrees(t, ~column)) return true;
  }
  return false;
}

MathTarget cofactor(MathTarget t, int input, int value) {
  MathTarget sub{t.inputs - 1, 0, 0};
  int next = 0;
  for (int row = 0; row < (1 << t.inputs); ++row) {
    if (((row >> input) & 1) != value) continue;
    sub.truth |= ((t.truth >> row) & 1) << next;
    sub.care |= ((t.care >> row) & 1) << next;
    ++next;
  }
  return sub;
}

int cardinality(unsigned mask) {
  int count = 0;
  for (; mask; mask &= mask - 1) ++count;
  return count;
}

bool verifies_read_set(MathTarget t, int readers) {
  const int rows = 1 << t.inputs;
  std::vector<int> differences;
  for (int a = 0; a < rows; ++a) {
    if (!((t.truth >> a) & 1)) continue;
    for (int b = 0; b < rows; ++b)
      if (((t.care ^ t.truth) >> b) & 1) differences.push_back(a ^ b);
  }
  // Any smaller separating set can be padded to readers-1 variables.
  for (int kept = 0; kept < rows; ++kept) {
    if (cardinality(kept) != readers - 1) continue;
    if (std::all_of(differences.begin(), differences.end(),
                    [kept](int difference) { return (kept & difference) != 0; }))
      return false;
  }
  return true;
}

// Enumerate all circuits with fewer than the claimed number of gates. The
// format caps claims at three here, so this uses at most two internal gates
// and three PIs. Each fanin and the output can be complemented freely.
bool small_witness(MathTarget t, int budget, std::array<Word, 6>& wires, int size) {
  if (constant(t)) return true;
  for (int i = 0; i < size; ++i)
    if (agrees(t, wires[i]) || agrees(t, ~wires[i])) return true;
  if (budget == 0) return false;
  // A gate with two copies of one wire, or a constant input, can be removed.
  for (int b = 1; b < size; ++b) {
    for (int a = 0; a < b; ++a) {
      for (int phase = 0; phase < 4; ++phase) {
        const Word lhs = (phase & 1) ? ~wires[a] : wires[a];
        const Word rhs = (phase & 2) ? ~wires[b] : wires[b];
        wires[size] = lhs & rhs;
        if (small_witness(t, budget - 1, wires, size + 1)) return true;
      }
    }
  }
  return false;
}

bool verifies_small(MathTarget t, int lower) {
  std::array<Word, 6> wires{};
  for (int row = 0; row < (1 << t.inputs); ++row)
    for (int i = 0; i < t.inputs; ++i)
      if ((row >> i) & 1) wires[i] |= Word{1} << row;
  return !small_witness(t, lower - 1, wires, t.inputs);
}

std::string token(std::istream& in) {
  std::string s;
  if (!(in >> s)) throw std::invalid_argument("missing certificate field");
  return s;
}

Word number(const std::string& s) {
  Word value = 0;
  const auto r = std::from_chars(s.data(), s.data() + s.size(), value);
  if (r.ec != std::errc{} || r.ptr != s.data() + s.size())
    throw std::invalid_argument("invalid unsigned certificate field");
  return value;
}

Word number(std::istream& in) { return number(token(in)); }

unsigned bounded(std::istream& in, unsigned max) {
  const Word x = number(in);
  if (x > max) throw std::invalid_argument("certificate field out of range");
  return static_cast<unsigned>(x);
}

const MathBound& premise(std::istream& in, const std::vector<MathBound>& nodes) {
  const Word id = number(in);
  if (id >= nodes.size()) throw std::invalid_argument("reference must name an earlier node");
  return nodes[static_cast<std::size_t>(id)];
}

int infer(std::istream& in, MathTarget t, const std::vector<MathBound>& nodes) {
  const std::string rule = token(in);
  if (rule == "trivial") return 0;
  if (rule == "nonliteral") {
    if (zero_gate(t)) throw std::invalid_argument("a zero-gate completion exists");
    return 1;
  }
  if (rule == "read") {
    const int k = bounded(in, t.inputs);
    if (k < 2 || !verifies_read_set(t, k))
      throw std::invalid_argument("claimed read-set floor fails");
    // A connected fanin-two cone with k distinct inputs needs >= k-1 gates.
    return k - 1;
  }
  if (rule == "small") {
    const int k = bounded(in, 3);
    if (t.inputs > 3 || k == 0 || !verifies_small(t, k))
      throw std::invalid_argument("claimed small-function floor fails");
    return k;
  }
  if (rule == "max") {
    const auto& left = premise(in, nodes);
    const auto& right = premise(in, nodes);
    if (!equal(t, left.target) || !equal(t, right.target))
      throw std::invalid_argument("composition premises have different targets");
    return std::max(left.lower, right.lower);
  }
  if (rule != "eliminate" && rule != "fanout")
    throw std::invalid_argument("unknown certificate rule");
  if (zero_gate(t)) throw std::invalid_argument("elimination needs a positive gate count");
  const unsigned last = (1u << t.inputs) - 1;
  const unsigned a = bounded(in, last), b = bounded(in, last);
  const Word endpoints = (Word{1} << a) | (Word{1} << b);
  if (a == b || (t.care & endpoints) != endpoints ||
      ((t.truth >> a) & 1) == ((t.truth >> b) & 1))
    throw std::invalid_argument("elimination needs two opposite cared rows");

  int least = std::numeric_limits<int>::max();
  for (int i = 0; i < t.inputs; ++i) {
    if (!((a ^ b) & (1u << i))) continue;
    const auto& low = premise(in, nodes);
    const auto& high = premise(in, nodes);
    if (!equal(low.target, cofactor(t, i, 0)) || !equal(high.target, cofactor(t, i, 1)))
      throw std::invalid_argument("restriction premise does not match its cofactor");
    int bound = 1 + std::max(low.lower, high.lower);
    if (rule == "fanout") {
      // A sole internal reader has a controlling value that also removes
      // its successor. A sole output reader requires a constant cofactor.
      const int control0 = constant(low.target)
          ? 1 + high.lower : std::max(2 + low.lower, 1 + high.lower);
      const int control1 = constant(high.target)
          ? 1 + low.lower : std::max(2 + high.lower, 1 + low.lower);
      bound = std::min(control0, control1);
    }
    least = std::min(least, bound);
  }
  return least;
}

}  // namespace

MathTarget pack_math_target(int n, const std::vector<std::uint8_t>& truth,
                            const std::vector<std::uint8_t>& care) {
  if (n < 0 || n > 6 || truth.size() != (std::size_t{1} << n) ||
      care.size() != truth.size())
    throw std::invalid_argument("mathematical certificates need 0 to 6 inputs and complete table dimensions");
  MathTarget packed{n, 0, 0};
  for (std::size_t row = 0; row < care.size(); ++row) {
    if (truth[row] > 1 || care[row] > 1) throw std::invalid_argument("non-Boolean table");
    if (!care[row]) continue;
    packed.care |= Word{1} << row;
    packed.truth |= Word(truth[row]) << row;
  }
  return packed;
}

MathBound check_math_certificate(std::istream& input, const MathTarget* expected) {
  std::string line;
  if (!std::getline(input, line))
    throw std::invalid_argument("missing mathematical certificate header");
  if (!line.empty() && line.back() == '\r') line.pop_back();
  if (line != "SYNSAT-AIG-BOUND-1")
    throw std::invalid_argument("unknown mathematical certificate format");
  std::vector<MathBound> nodes;
  while (std::getline(input, line)) {
    std::istringstream fields(line);
    const std::string first = token(fields);
    if (first == "root") {
      const auto result = premise(fields, nodes);
      std::string extra;
      if (fields >> extra || input >> extra || input.bad())
        throw std::invalid_argument("unexpected data after the certificate root");
      if (expected && !equal(result.target, *expected))
        throw std::invalid_argument("certificate root does not match the synthesis target");
      return result;
    }
    const Word n = number(first), truth = number(fields), care = number(fields);
    if (n > 6 || (n < 6 && (care >> (1u << n))) || (truth & ~care))
      throw std::invalid_argument("invalid packed partial function");
    const MathTarget t{static_cast<int>(n), truth, care};
    const int lower = infer(fields, t, nodes);
    std::string extra;
    if (fields >> extra) throw std::invalid_argument("extra certificate node fields");
    nodes.push_back({t, lower});
  }
  throw std::invalid_argument("missing mathematical certificate root");
}

}  // namespace synsat
