#include "synthesis.hpp"

#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

std::uint64_t parse_u64(const std::string& text) {
  std::size_t used = 0;
  const unsigned long long value = std::stoull(text, &used, 0);
  if (used != text.size()) throw std::invalid_argument("invalid integer: " + text);
  return static_cast<std::uint64_t>(value);
}

int parse_int(const std::string& text) {
  std::size_t used = 0;
  const int value = std::stoi(text, &used, 10);
  if (used != text.size()) throw std::invalid_argument("invalid integer: " + text);
  return value;
}

std::string json_escape(const std::string& text) {
  std::ostringstream out;
  for (unsigned char ch : text) {
    if (ch == '"' || ch == '\\') out << '\\' << ch;
    else if (ch == '\n') out << "\\n";
    else if (ch == '\r') out << "\\r";
    else if (ch == '\t') out << "\\t";
    else out << ch;
  }
  return out.str();
}

void write_cnf(const std::string& path, int variables,
               const std::vector<std::vector<int>>& clauses) {
  std::ofstream output(path);
  if (!output) throw std::runtime_error("cannot open CNF output: " + path);
  output << "p cnf " << variables << ' ' << clauses.size() << '\n';
  for (const auto& clause : clauses) {
    for (int literal : clause) output << literal << ' ';
    output << "0\n";
  }
}

void print_usage() {
  std::cerr
      << "usage: synsat_synth_cli --n N --tt HEX [--care HEX] --start LB --max K "
         "[--no-cegar] [--initial-rows N] [--seed N] [--cegar-order random|first] "
         "[--truth-table-ops] [--prefix-colex] [--full-noreapply] "
         "[--reduce lbd|size|scope] [--restart geometric|luby] [--proof-prefix PATH]\n"
      << "truth-table bit t is the target value at assignment row t; input i is bit i of t.\n"
      << "--start must be a proved lower bound for nontrivial functions. The search is minimum-only.\n";
}

} // namespace

int main(int argc, char** argv) {
  try {
    int n = -1;
    int start = -1;
    int max_budget = -1;
    int initial_rows = 4;
    std::uint64_t seed = 0;
    bool have_tt = false;
    std::uint64_t truth_bits = 0;
    std::uint64_t care_bits = 0;
    bool have_care = false;
    std::string proof_prefix;
    synsat::AigOptions options;

    for (int index = 1; index < argc; ++index) {
      const std::string arg = argv[index];
      auto take_value = [&](const char* name) -> std::string {
        if (index + 1 >= argc) {
          throw std::invalid_argument(std::string("missing value after ") + name);
        }
        return argv[++index];
      };
      if (arg == "--help" || arg == "-h") {
        print_usage();
        return 0;
      } else if (arg == "--n") {
        n = parse_int(take_value("--n"));
      } else if (arg == "--tt") {
        truth_bits = parse_u64(take_value("--tt"));
        have_tt = true;
      } else if (arg == "--care") {
        care_bits = parse_u64(take_value("--care"));
        have_care = true;
      } else if (arg == "--start") {
        start = parse_int(take_value("--start"));
      } else if (arg == "--max") {
        max_budget = parse_int(take_value("--max"));
      } else if (arg == "--initial-rows") {
        initial_rows = parse_int(take_value("--initial-rows"));
      } else if (arg == "--seed") {
        seed = parse_u64(take_value("--seed"));
      } else if (arg == "--cegar-order") {
        const std::string order = take_value("--cegar-order");
        if (order == "random") options.cegar_row_policy = synsat::CegarRowPolicy::SeededRandom;
        else if (order == "first") options.cegar_row_policy = synsat::CegarRowPolicy::FirstCounterexample;
        else throw std::invalid_argument("unknown CEGAR row order: " + order);
      } else if (arg == "--no-cegar") {
        options.cegar = false;
      } else if (arg == "--truth-table-ops") {
        options.truth_table_operators = true;
      } else if (arg == "--prefix-colex") {
        options.prefix_colex = true;
      } else if (arg == "--full-noreapply") {
        options.full_no_reapplication = true;
      } else if (arg == "--reduce") {
        const std::string policy = take_value("--reduce");
        if (policy == "lbd") options.reduce_policy = synsat::ReducePolicy::Lbd;
        else if (policy == "size") options.reduce_policy = synsat::ReducePolicy::Size;
        else if (policy == "scope") options.reduce_policy = synsat::ReducePolicy::Scope;
        else throw std::invalid_argument("unknown clause-reduction policy: " + policy);
      } else if (arg == "--restart") {
        const std::string policy = take_value("--restart");
        if (policy == "geometric") options.restart_policy = synsat::RestartPolicy::Geometric;
        else if (policy == "luby") options.restart_policy = synsat::RestartPolicy::Luby;
        else throw std::invalid_argument("unknown restart policy: " + policy);
      } else if (arg == "--proof-prefix") {
        proof_prefix = take_value("--proof-prefix");
        options.produce_proof = true;
      } else {
        throw std::invalid_argument("unknown option: " + arg);
      }
    }

    if (n < 0 || n > 6 || !have_tt || start < 0 || max_budget < 0) {
      print_usage();
      return 2;
    }
    const int row_count = 1 << n;
    const std::uint64_t full_mask =
        row_count == 64 ? UINT64_MAX : ((std::uint64_t{1} << row_count) - 1);
    if ((truth_bits & ~full_mask) != 0) {
      throw std::invalid_argument("truth table has bits outside its 2^n rows");
    }
    if (!have_care) care_bits = full_mask;
    if ((care_bits & ~full_mask) != 0) {
      throw std::invalid_argument("care mask has bits outside its 2^n rows");
    }
    options.initial_rows = initial_rows;
    options.seed = seed;

    std::vector<std::uint8_t> truth(static_cast<std::size_t>(row_count));
    std::vector<std::uint8_t> care(static_cast<std::size_t>(row_count));
    for (int row = 0; row < row_count; ++row) {
      truth[static_cast<std::size_t>(row)] =
          static_cast<std::uint8_t>((truth_bits >> row) & 1U);
      care[static_cast<std::size_t>(row)] =
          static_cast<std::uint8_t>((care_bits >> row) & 1U);
    }

    const auto on_budget = [&](const synsat::AigBudgetResult& budget,
                               double seconds) {
      std::string cnf_path;
      std::string drup_path;
      if (!proof_prefix.empty() && budget.status == synsat::AigStatus::Unsat) {
        const std::string stem = proof_prefix + ".k" + std::to_string(budget.budget);
        cnf_path = stem + ".cnf";
        drup_path = stem + ".drup";
        write_cnf(cnf_path, budget.variables, budget.cnf);
        std::ofstream proof(drup_path);
        if (!proof) throw std::runtime_error("cannot open DRUP output: " + drup_path);
        proof << budget.drup;
      }

      std::cout << "{\"k\":" << budget.budget
                << ",\"status\":\"" << synsat::aig_status_name(budget.status)
                << "\",\"seconds\":" << std::setprecision(8) << seconds
                << ",\"rows\":" << budget.rows_added
                << ",\"variables\":" << budget.variables
                << ",\"clauses\":" << budget.clauses
                << ",\"conflicts\":" << budget.stats.conflicts
                << ",\"decisions\":" << budget.stats.decisions
                << ",\"propagations\":" << budget.stats.propagations
                << ",\"restarts\":" << budget.stats.restarts
                << ",\"learned\":" << budget.stats.learned
                << ",\"deleted\":" << budget.stats.deleted;
      if (!cnf_path.empty()) {
        std::cout << ",\"proof_cnf\":\"" << json_escape(cnf_path)
                  << "\",\"proof_drup\":\"" << json_escape(drup_path) << "\"";
      }
      std::cout << "}\n";
      std::cout.flush();
    };

    const synsat::AigMinimumResult result =
        synsat::minimum_aig(n, truth, care, start, max_budget, options, on_budget);
    if (result.status == synsat::AigStatus::Sat) {
      std::cout << "{\"final\":\"SAT\",\"steps\":" << result.steps;
      if (result.output_is_constant) {
        std::cout << ",\"constant\":" << result.constant_value;
      } else {
        std::cout << ",\"out\":[" << result.output_node << ','
                  << (result.output_inverted ? 1 : 0) << ']';
      }
      std::cout << ",\"gates\":[";
      for (std::size_t index = 0; index < result.gates.size(); ++index) {
        if (index) std::cout << ',';
        const synsat::AigGate& gate = result.gates[index];
        std::cout << '[' << gate.truth_table << ',' << gate.fanin0 << ','
                  << gate.fanin1 << ']';
      }
      std::cout << "]}\n";
    } else if (result.status == synsat::AigStatus::Unsat) {
      std::cout << "{\"final\":\"UNSAT_WITHIN_RANGE\",\"start\":" << start
                << ",\"max\":" << max_budget << "}\n";
    } else {
      std::cout << "{\"final\":\"UNKNOWN\"}\n";
      return 1;
    }
    return 0;
  } catch (const std::exception& error) {
    std::cerr << "synsat_synth_cli: " << error.what() << '\n';
    return 2;
  }
}
