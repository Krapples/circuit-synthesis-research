#include "math_certificate.hpp"

#include <algorithm>
#include <array>
#include <bitset>
#include <charconv>
#include <istream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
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

constexpr unsigned kThreeInputMask = 0xff;
constexpr unsigned kSignalCount = 128;
constexpr unsigned kSignalBits = 7;
constexpr int kSmallMaxGates = 6;

unsigned signal_id(unsigned table) {
  return ((table & 1) ? table ^ kThreeInputMask : table) >> 1;
}

const std::array<int, kSignalCount>& small_minima() {
  static const auto minima = [] {
    // The three primary input columns; representatives have a zero at row 0.
    const std::array<unsigned, 3> inputs{signal_id(0xaa), signal_id(0xcc), signal_id(0xf0)};
    using Signals = std::bitset<kSignalCount>;
    std::array<std::array<Signals, kSignalCount>, kSignalCount> combine{};
    for (unsigned a = 1; a < kSignalCount; ++a) {
      for (unsigned b = 1; b < a; ++b) {
        for (unsigned lhs : {a << 1, (a << 1) ^ kThreeInputMask})
          for (unsigned rhs : {b << 1, (b << 1) ^ kThreeInputMask})
            combine[a][b].set(signal_id(lhs & rhs));
        combine[b][a] = combine[a][b];
      }
    }
    std::array<int, kSignalCount> minimum;
    minimum.fill(kSmallMaxGates + 1);
    minimum[0] = 0;
    for (unsigned id : inputs) minimum[id] = 0;
    unsigned missing = kSignalCount - 1 - static_cast<unsigned>(inputs.size());

    // A minimum circuit can bypass constant gates and gates whose signals
    // are already present up to complement. Its future extensions depend
    // only on the available signals, regardless of how sharing produced them.
    // A state packs the sorted IDs of the internal signals, seven bits each.
    std::unordered_set<Word> frontier{0};
    for (int gates = 1; gates <= kSmallMaxGates; ++gates) {
      std::unordered_set<Word> next;
      const int wires = static_cast<int>(inputs.size()) + gates - 1;
      for (Word state : frontier) {
        std::array<unsigned, 3 + kSmallMaxGates - 1> signal{};
        std::copy(inputs.begin(), inputs.end(), signal.begin());
        for (int i = 3; i < wires; ++i)
          signal[i] = (state >> (kSignalBits * (i - 3))) & (kSignalCount - 1);
        Signals candidates;
        for (int a = 1; a < wires; ++a)
          for (int b = 0; b < a; ++b)
            candidates |= combine[signal[a]][signal[b]];
        candidates.reset(0);
        for (int i = 0; i < wires; ++i) candidates.reset(signal[i]);
        for (unsigned id = 1; id < kSignalCount; ++id) {
          if (!candidates.test(id)) continue;
          if (minimum[id] > gates) {
            minimum[id] = gates;
            if (--missing == 0) return minimum;
          }
          if (gates == kSmallMaxGates) continue;
          const auto slot = std::lower_bound(signal.begin() + 3, signal.begin() + wires, id);
          const unsigned shift = kSignalBits * static_cast<unsigned>(slot - signal.begin() - 3);
          const Word mask = (Word{1} << shift) - 1;
          next.insert((state & mask) | (Word{id} << shift) | ((state & ~mask) << kSignalBits));
        }
      }
      frontier.swap(next);
    }
    return minimum;
  }();
  return minima;
}

int small_minimum(MathTarget t) {
  // Lift a smaller target by adding dummy inputs. Conversely fixing those
  // inputs in any realizing AIG cannot increase its gate count.
  unsigned truth = 0, care = 0;
  for (unsigned row = 0; row < 8; ++row) {
    const unsigned original = row & ((1u << t.inputs) - 1);
    truth |= static_cast<unsigned>((t.truth >> original) & 1) << row;
    care |= static_cast<unsigned>((t.care >> original) & 1) << row;
  }
  const auto& minima = small_minima();
  int best = kSmallMaxGates + 1;
  const unsigned free = kThreeInputMask ^ care;
  for (unsigned fill = free;; fill = (fill - 1) & free) {
    best = std::min(best, minima[signal_id(truth | fill)]);
    if (fill == 0 || best == 0) return best;
  }
}

constexpr unsigned kFourInputMask = 0xffff;
constexpr int kFourMaxGates = certified_four_input_cap - 1;
using FourWires = std::array<unsigned, 4 + kFourMaxGates - 1>;

const std::array<std::uint8_t, 32768>& four_minima() {
  static const auto minima = [] {
    constexpr std::array<unsigned, 4> primary{0xaaaa, 0xcccc, 0xf0f0, 0xff00};
    std::array<std::uint8_t, 32768> minimum;
    minimum.fill(certified_four_input_cap);
    minimum[0] = 0;
    for (unsigned input : primary) minimum[input >> 1] = 0;

    // Each state records its sorted set of nonconstant, non-primary signals.
    // Available truth tables suffice for every later AND. In a minimum AIG,
    // a gate coinciding with an available signal up to phase can be bypassed.
    std::unordered_set<Word> frontier{0};
    for (int gates = 1; gates <= kFourMaxGates; ++gates) {
      std::unordered_set<Word> next;
      const int wires = 4 + gates - 1;
      for (Word state : frontier) {
        FourWires values{};
        std::copy(primary.begin(), primary.end(), values.begin());
        for (int i = 4; i < wires; ++i)
          values[i] = (state >> (16 * (i - 4))) & kFourInputMask;
        const auto add = [&](unsigned value) {
          if (value & 1) value ^= kFourInputMask;
          auto& lower = minimum[value >> 1];
          if (gates < lower) lower = static_cast<std::uint8_t>(gates);
          if (gates == kFourMaxGates || value == 0 ||
              std::find(values.begin(), values.begin() + wires, value) != values.begin() + wires)
            return;
          const auto slot = std::lower_bound(values.begin() + 4, values.begin() + wires, value);
          const int shift = 16 * static_cast<int>(slot - values.begin() - 4);
          const Word prefix = (Word{1} << shift) - 1;
          next.insert((state & prefix) | (Word{value} << shift) |
                      ((state & ~prefix) << 16));
        };
        for (int a = 1; a < wires; ++a) {
          for (int b = 0; b < a; ++b) {
            const unsigned x = values[a], y = values[b];
            add(x & y);
            add((x ^ kFourInputMask) & y);
            add(x & (y ^ kFourInputMask));
            add((x ^ kFourInputMask) & (y ^ kFourInputMask));
          }
        }
      }
      frontier.swap(next);
    }
    return minimum;
  }();
  return minima;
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
    const int k = bounded(in, kSmallMaxGates);
    if (t.inputs > 3 || k == 0 || small_minimum(t) < k)
      throw std::invalid_argument("claimed small-function floor fails");
    return k;
  }
  if (rule == "small4") {
    const int k = bounded(in, certified_four_input_cap);
    if (k == 0 || independent_four_input_lower_bound(t) < k)
      throw std::invalid_argument("claimed four-input enumeration floor fails");
    return k;
  }
  if (rule == "max") {
    const auto& left = premise(in, nodes);
    const auto& right = premise(in, nodes);
    if (!equal(t, left.target) || !equal(t, right.target))
      throw std::invalid_argument("composition premises have different targets");
    return std::max(left.lower, right.lower);
  }
  if (rule == "npn") {
    const auto& source = premise(in, nodes);
    if (source.target.inputs != t.inputs)
      throw std::invalid_argument("NPN premise has a different input count");
    std::array<unsigned, 6> permutation{};
    unsigned used = 0;
    for (int i = 0; i < t.inputs; ++i) {
      permutation[i] = bounded(in, t.inputs - 1);
      const unsigned bit = 1u << permutation[i];
      if (used & bit) throw std::invalid_argument("NPN axes must be a permutation");
      used |= bit;
    }
    const unsigned phase = bounded(in, (1u << t.inputs) - 1);
    const unsigned complement = bounded(in, 1);
    for (unsigned row = 0; row < (1u << t.inputs); ++row) {
      unsigned mapped = phase;
      for (int i = 0; i < t.inputs; ++i)
        mapped ^= ((row >> i) & 1u) << permutation[i];
      const Word cared = (t.care >> row) & 1;
      if (cared != ((source.target.care >> mapped) & 1) ||
          (cared && ((t.truth >> row) & 1) != (((source.target.truth >> mapped) & 1) ^ complement)))
        throw std::invalid_argument("NPN transform does not match the target");
    }
    // This bijection and its inverse only rename inputs and complement
    // input/output edges, so they preserve the minimum counted gate size.
    return source.lower;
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

int checked_first_gate_floor(MathTarget target, int first, int second, int operation,
    const std::array<MathBound, 2>& first_restrictions,
    const std::array<MathBound, 2>& second_restrictions) {
  if (target.inputs < 2 || target.inputs > 6 || first < 0 || first >= second ||
      second >= target.inputs || (operation != 2 && operation != 4 &&
                                  operation != 8 && operation != 14))
    throw std::invalid_argument("invalid first-gate premise");
  int floor = 1;
  for (int pin = 0; pin < 2; ++pin) {
    const int axis = pin == 0 ? first : second;
    const auto& bounds = pin == 0 ? first_restrictions : second_restrictions;
    for (int value = 0; value < 2; ++value) {
      const auto& bound = bounds[value];
      if (!equal(bound.target, cofactor(target, axis, value)))
        throw std::invalid_argument("first-gate premise is not the required cofactor");
      const int row = value << pin;
      const bool controlling = ((operation >> row) & 1) ==
                               ((operation >> (row | (1 << (1 - pin)))) & 1);
      // Fixing either pin makes the gate unary or constant. When it
      // becomes constant and the target is nonconstant, it cannot be
      // the output and at least one of its readers simplifies too.
      const int removed = controlling && !constant(bound.target) ? 2 : 1;
      floor = std::max(floor, removed + bound.lower);
    }
  }
  return floor;
}

int independent_four_input_lower_bound(MathTarget t) {
  if (t.inputs != 4 || (t.care & ~Word{kFourInputMask}) || (t.truth & ~t.care))
    throw std::invalid_argument("invalid four-input enumeration target");
  const auto& minima = four_minima();
  const auto truth = static_cast<unsigned>(t.truth);
  const auto free = kFourInputMask ^ static_cast<unsigned>(t.care);
  int best = certified_four_input_cap;
  for (unsigned fill = free;; fill = (fill - 1) & free) {
    unsigned table = truth | fill;
    if (table & 1) table ^= kFourInputMask;
    best = std::min(best, static_cast<int>(minima[table >> 1]));
    if (fill == 0 || best == 0) return best;
  }
}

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
