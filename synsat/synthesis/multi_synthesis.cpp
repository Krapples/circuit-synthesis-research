#include "multi_synthesis.hpp"

#include <algorithm>
#include <cstdlib>
#include <limits>
#include <map>
#include <stdexcept>

namespace synsat {
namespace {

using Table = std::uint64_t;

Table table_mask(int inputs) {
  return inputs == 6 ? ~Table(0) : (Table(1) << (1 << inputs)) - 1;
}

int bit_count(Table bits) {
  int count = 0;
  while (bits) {
    bits &= bits - 1;
    ++count;
  }
  return count;
}

Table input_table(int inputs, int axis) {
  Table bits = 0;
  for (int row = 0; row < (1 << inputs); ++row)
    if ((row >> axis) & 1) bits |= Table(1) << row;
  return bits;
}

bool valid_targets(int inputs, const std::vector<MultiTarget>& targets) {
  if (inputs < 0 || inputs > 6 || targets.empty()) return false;
  const Table full = table_mask(inputs);
  return std::all_of(targets.begin(), targets.end(), [=](const MultiTarget& target) {
    return ((target.truth | target.care) & ~full) == 0;
  });
}

bool valid_wire(int wire, int count, MultiBasis basis) {
  return wire != 0 && wire >= -count && wire <= count &&
         (wire >= -1 || basis == MultiBasis::FreeComplement);
}

Table read_wire(const std::vector<Table>& values, int wire, Table mask) {
  return wire < 0 ? values[-wire] ^ mask : values[wire];
}

void prune_dead(int inputs, MultiWitness& witness) {
  const int first = inputs + 2;
  const int count = first + static_cast<int>(witness.gates.size());
  std::vector<int> remap(count, 0);
  for (int output : witness.outputs) remap[std::abs(output)] = 1;
  for (int wire = count - 1; wire >= first; --wire) {
    if (!remap[wire]) continue;
    const MultiGate gate = witness.gates[wire - first];
    remap[std::abs(gate.left)] = remap[std::abs(gate.right)] = 1;
  }
  for (int wire = 0; wire < first; ++wire) remap[wire] = wire;
  const auto translate = [&](int wire) { return wire < 0 ? -remap[-wire] : remap[wire]; };
  int kept = 0;
  for (int wire = first; wire < count; ++wire) {
    if (!remap[wire]) continue;
    const MultiGate gate = witness.gates[wire - first];
    remap[wire] = first + kept;
    witness.gates[kept++] = {translate(gate.left), translate(gate.right)};
  }
  witness.gates.resize(kept);
  for (int& output : witness.outputs) output = translate(output);
}

// A single cofactor cache and gate table serve every output. Try shared
// variable orders and retain the smallest live union of the output cones.
class JointBuilder {
public:
  JointBuilder(int inputs, MultiBasis basis) : inputs_(inputs), basis_(basis) {}

  int build(const std::vector<int>& order, Table function, int depth) {
    if (!function) return 1;
    if (function == table_mask(inputs_)) return -1;
    const auto key = std::make_pair(depth, function);
    if (const auto it = cofactors_.find(key); it != cofactors_.end()) return it->second;
    const int signal = order[depth];
    const int axis = signal - 2;
    const Table axis_mask = input_table(inputs_, axis);
    const Table low = function & ~axis_mask;
    const Table high = function & axis_mask;
    const int lo = build(order, low | (low << (1 << axis)), depth + 1);
    const int hi = build(order, high | (high >> (1 << axis)), depth + 1);
    int value = lo;
    if (lo != hi) {
      const int when_low = conjoin(negate(signal), lo);
      const int when_high = conjoin(signal, hi);
      const int low_miss = negate(when_low);
      const int high_miss = negate(when_high);
      value = negate(conjoin(low_miss, high_miss));
    }
    cofactors_.emplace(key, value);
    return value;
  }

  MultiWitness witness;

private:
  int gate(int left, int right) {
    const auto key = std::make_pair(left, right);
    const int next = inputs_ + 2 + static_cast<int>(witness.gates.size());
    const auto [it, fresh] = gates_.emplace(key, next);
    if (fresh) witness.gates.push_back({left, right});
    return it->second;
  }

  int negate(int wire) {
    if (std::abs(wire) == 1 || basis_ == MultiBasis::FreeComplement) return -wire;
    if (wire >= inputs_ + 2) {
      const auto& source = witness.gates[wire - inputs_ - 2];
      if (source.right == 0) return source.left;
    }
    return gate(wire, 0);
  }

  int conjoin(int left, int right) {
    if (left == 1 || right == 1 || left == -right) return 1;
    if (left == right || right == -1) return left;
    if (left == -1) return right;
    if (left > right) std::swap(left, right);
    return gate(left, right);
  }

  int inputs_;
  MultiBasis basis_;
  std::map<std::pair<int, Table>, int> cofactors_;
  std::map<std::pair<int, int>, int> gates_;
};

MultiWitness construct(int inputs, const std::vector<MultiTarget>& targets, MultiBasis basis) {
  std::vector<int> order;
  for (int i = 0; i < inputs; ++i) order.push_back(i + 2);
  MultiWitness best;
  for (int attempt = 0; attempt < std::max(1, inputs); ++attempt) {
    JointBuilder builder(inputs, basis);
    for (const auto& target : targets)
      builder.witness.outputs.push_back(builder.build(order, target.truth & target.care, 0));
    prune_dead(inputs, builder.witness);
    if (!attempt || builder.witness.gates.size() < best.gates.size())
      best = std::move(builder.witness);
    if (!order.empty()) std::rotate(order.begin(), order.begin() + 1, order.end());
  }
  return best;
}

int output_lower_bound(int inputs, const std::vector<MultiTarget>& targets, MultiBasis basis,
                       bool component_support_bound) {
  const Table full = table_mask(inputs);
  const bool free_complement = basis == MultiBasis::FreeComplement;
  const auto canonical = [=](Table table) {
    return free_complement ? std::min(table, table ^ full) : table;
  };
  std::vector<Table> primary;
  for (int i = 0; i < inputs; ++i) primary.push_back(input_table(inputs, i));
  std::vector<Table> available{0, full};
  for (Table table : primary) {
    available.push_back(table);
    if (free_complement) available.push_back(table ^ full);
  }
  std::map<Table, MultiTarget> complete;
  std::vector<MultiTarget> partial;
  int support_bound = 0;
  std::vector<Table> support_masks;
  for (const auto& target : targets) {
    Table support_mask = 0;
    for (int i = 0; i < inputs; ++i) {
      const int stride = 1 << i;
      const Table differs = target.truth ^ (target.truth >> stride);
      const Table both_cared = target.care & (target.care >> stride);
      if (differs & both_cared & ~primary[i]) support_mask |= Table(1) << i;
    }
    support_masks.push_back(support_mask);
    const int support = bit_count(support_mask);
    // The rooted output cone has at most one more distinct input than binary
    // gates, even when edges share subexpressions or pass through unary gates.
    support_bound = std::max(support_bound, support - 1);
    if (std::any_of(available.begin(), available.end(), [&](Table table) {
          return ((table ^ target.truth) & target.care) == 0;
        })) continue;
    if (target.care == full) complete.try_emplace(canonical(target.truth), target);
    else partial.push_back(target);
  }
  const auto incompatible = [=](const MultiTarget& a, const MultiTarget& b) {
    const Table common_care = a.care & b.care;
    const Table different = (a.truth ^ b.truth) & common_care;
    return different != 0 && (!free_complement || different != common_care);
  };
  // Distinct canonical complete targets are an incompatibility clique.
  // Add partial targets only when neither phase of any existing clique
  // member can use the same wire on their overlapping care rows.
  std::vector<MultiTarget> clique;
  for (const auto& entry : complete) clique.push_back(entry.second);
  for (const auto& target : partial)
    if (std::all_of(clique.begin(), clique.end(), [&](const MultiTarget& existing) {
          return incompatible(target, existing);
        })) clique.push_back(target);
  if (component_support_bound) {
    std::vector<int> parent(inputs);
    for (int i = 0; i < inputs; ++i) parent[i] = i;
    const auto root = [&](int x) {
      while (parent[x] != x) x = parent[x];
      return x;
    };
    Table vertices = 0;
    for (Table support : support_masks) {
      vertices |= support;
      int first = -1;
      for (int i = 0; i < inputs; ++i) {
        if (!((support >> i) & 1)) continue;
        if (first < 0) first = i;
        else {
          const int a = root(first), b = root(i);
          if (a != b) parent[b] = a;
        }
      }
    }
    int components = 0;
    for (int i = 0; i < inputs; ++i)
      if (((vertices >> i) & 1) && root(i) == i) ++components;
    const int connected_support_bound = bit_count(vertices) - components;
    support_bound = std::max(support_bound, connected_support_bound);
  }
  return std::max(support_bound, static_cast<int>(clique.size()));
}

class Encoding {
public:
  Encoding(int inputs, MultiBasis basis, int budget, const std::vector<MultiTarget>& targets) {
    const int rows = 1 << inputs;
    Table care = 0;
    for (const auto& target : targets) care |= target.care;
    solver_.add_clause({-1});
    std::vector<std::vector<int>> values(inputs + 2, std::vector<int>(rows, 1));
    for (int axis = 0; axis < inputs; ++axis)
      for (int row = 0; row < rows; ++row)
        values[axis + 2][row] = ((row >> axis) & 1) ? -1 : 1;
    const auto read = [&](int wire, int row) {
      return wire < 0 ? -values[-wire][row] : values[wire][row];
    };
    for (int index = 0; index < budget; ++index) {
      const auto signals = wires(static_cast<int>(values.size()), basis);
      values.emplace_back(rows);
      for (int row = 0; row < rows; ++row)
        if ((care >> row) & 1) values.back()[row] = new_variable();
      auto& choices = gates_.emplace_back();
      // Constant-AND padding gives the encoding at-most-budget semantics.
      choices.push_back({new_variable(), {1, 1}});
      for (int left : signals) {
        if (std::abs(left) == 1) continue;
        if (basis == MultiBasis::CountedNot) choices.push_back({new_variable(), {left, 0}});
        for (int right : signals)
          if (left < right && std::abs(left) != std::abs(right) && std::abs(right) != 1)
            choices.push_back({new_variable(), {left, right}});
      }
      require_one(choices);
      for (const auto& choice : choices) {
        const auto [left, right] = choice.value;
        const int disabled = -choice.variable;
        for (int row = 0; row < rows; ++row) {
          if (!((care >> row) & 1)) continue;
          const int out = values.back()[row];
          const int a = read(left, row);
          if (right == 0) {
            solver_.add_clause({disabled, a, out});
            solver_.add_clause({disabled, -a, -out});
          } else {
            const int b = read(right, row);
            solver_.add_clause({disabled, -out, a});
            solver_.add_clause({disabled, -out, b});
            solver_.add_clause({disabled, out, -a, -b});
          }
        }
      }
    }
    for (const auto& target : targets) {
      auto& choices = outputs_.emplace_back();
      for (int wire : wires(static_cast<int>(values.size()), basis)) {
        const int selector = new_variable();
        choices.push_back({selector, wire});
        for (int row = 0; row < rows; ++row) {
          if (!((target.care >> row) & 1)) continue;
          const int value = read(wire, row);
          solver_.add_clause({-selector, ((target.truth >> row) & 1) ? value : -value});
        }
      }
      require_one(choices);
    }
  }

  Result solve(std::uint64_t conflict_limit) {
    solver_.set_limits(conflict_limit, 0);
    return solver_.solve();
  }

  std::uint64_t conflicts() const { return solver_.stats().conflicts; }

  MultiWitness decode() const {
    MultiWitness witness;
    for (const auto& choices : gates_) witness.gates.push_back(selected(choices));
    for (const auto& choices : outputs_) witness.outputs.push_back(selected(choices));
    return witness;
  }

private:
  template <typename T> struct Choice { int variable; T value; };

  static std::vector<int> wires(int end, MultiBasis basis) {
    std::vector<int> result{-1, 1};
    for (int wire = 2; wire < end; ++wire) {
      result.push_back(wire);
      if (basis == MultiBasis::FreeComplement) result.push_back(-wire);
    }
    return result;
  }

  int new_variable() {
    if (variables_ == std::numeric_limits<int>::max() / 2)
      throw std::length_error("multi-output encoding exceeds SAT literal limit");
    return ++variables_;
  }

  template <typename T> void require_one(const std::vector<Choice<T>>& choices) {
    std::vector<int> literals;
    for (const auto& choice : choices) literals.push_back(choice.variable);
    // Each active selector enforces a complete relation on every cared row.
    // Choosing any active selector preserves the relation, even if several are true.
    solver_.add_clause(literals);
  }

  template <typename T> T selected(const std::vector<Choice<T>>& choices) const {
    const auto& model = solver_.model();
    for (const auto& choice : choices)
      if (model.at(choice.variable - 1) > 0) return choice.value;
    throw std::logic_error("SAT model is missing a multi-output selector");
  }

  Solver solver_;
  int variables_ = 1;
  std::vector<std::vector<Choice<MultiGate>>> gates_;
  std::vector<std::vector<Choice<int>>> outputs_;
};

}  // namespace

bool verify_multi(int inputs, const std::vector<MultiTarget>& targets,
                  MultiBasis basis, const MultiWitness& witness) {
  if (!valid_targets(inputs, targets) || targets.size() != witness.outputs.size()) return false;
  const Table full = table_mask(inputs);
  std::vector<Table> values{0, 0};
  for (int axis = 0; axis < inputs; ++axis) values.push_back(input_table(inputs, axis));
  for (const auto& gate : witness.gates) {
    const int count = static_cast<int>(values.size()) - 1;
    if (!valid_wire(gate.left, count, basis)) return false;
    const Table left = read_wire(values, gate.left, full);
    if (!gate.right) {
      if (basis != MultiBasis::CountedNot) return false;
      values.push_back(left ^ full);
    } else {
      if (!valid_wire(gate.right, count, basis)) return false;
      values.push_back(left & read_wire(values, gate.right, full));
    }
  }
  for (std::size_t i = 0; i < targets.size(); ++i) {
    const int wire = witness.outputs[i];
    if (!valid_wire(wire, static_cast<int>(values.size()) - 1, basis) ||
        ((read_wire(values, wire, full) ^ targets[i].truth) & targets[i].care)) return false;
  }
  return true;
}

MultiSynthesisResult synthesize_multi(int inputs, const std::vector<MultiTarget>& targets,
                                     MultiBasis basis, int max_gates,
                                     std::uint64_t conflict_limit,
                                     bool component_support_bound) {
  if (!valid_targets(inputs, targets) || max_gates < 0)
    throw std::invalid_argument("multi-output synthesis needs 0–6 inputs, valid targets and a budget");
  MultiSynthesisResult result;
  MultiWitness upper = construct(inputs, targets, basis);
  if (!verify_multi(inputs, targets, basis, upper))
    throw std::logic_error("joint constructive witness failed simulation");
  result.lower_bound = output_lower_bound(inputs, targets, basis, component_support_bound);
  result.initial_lower_bound = result.lower_bound;
  for (int budget = result.lower_bound; budget <= max_gates; ++budget) {
    if (static_cast<std::size_t>(budget) == upper.gates.size()) {
      result.status = Result::Sat;
      result.witness = std::move(upper);
      return result;
    }
    Encoding encoding(inputs, basis, budget, targets);
    ++result.sat_calls;
    result.status = encoding.solve(conflict_limit);
    result.conflicts += encoding.conflicts();
    if (result.status == Result::Unknown) return result;
    if (result.status == Result::Sat) {
      result.witness = encoding.decode();
      prune_dead(inputs, result.witness);
      if (!verify_multi(inputs, targets, basis, result.witness) ||
          result.witness.gates.size() != static_cast<std::size_t>(budget))
        throw std::logic_error("multi-output SAT model failed minimum witness validation");
      return result;
    }
    ++result.lower_bound;
  }
  result.status = Result::Unsat;
  return result;
}

}  // namespace synsat
