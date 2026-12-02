#include "math_certificate_store.hpp"

#include "complexity_bounds.hpp"
#include "math_certificate.hpp"

#include <fstream>
#include <optional>
#include <random>
#include <sstream>
#include <stdexcept>
#include <system_error>
#include <utility>

namespace synsat {
namespace {

namespace fs = std::filesystem;

std::optional<StoredMathCertificate> load_certificate(const fs::path& path,
                                                      const MathTarget& target) {
  std::ifstream input(path, std::ios::binary);
  if (!input) return std::nullopt;
  std::ostringstream contents;
  contents << input.rdbuf();
  if (input.bad() || !contents) return std::nullopt;
  auto text = contents.str();
  std::istringstream proof(text);
  try {
    const auto bound = check_math_certificate(proof, &target);
    return StoredMathCertificate{path, std::move(text), bound.lower, true};
  } catch (const std::invalid_argument&) {
    return std::nullopt;
  }
}

fs::path reserve_stage(const fs::path& directory) {
  std::random_device random;
  for (int attempt = 0; attempt < 16; ++attempt) {
    std::ostringstream name;
    name << ".math-write-" << std::hex << random() << '-' << random();
    const auto path = directory / name.str();
    if (fs::create_directory(path)) return path;
  }
  throw std::runtime_error("cannot reserve a mathematical certificate staging directory");
}

}  // namespace

StoredMathCertificate get_math_certificate(const fs::path& directory, int n,
                                            const std::vector<std::uint8_t>& truth,
                                            const std::vector<std::uint8_t>& care,
                                            bool enumerate_four) {
  const auto target = pack_math_target(n, truth, care);
  std::ostringstream name;
  name << "aig-bound-1-" << (enumerate_four && n >= 4 ? "four-" : "") << 'n' << n
       << '-' << std::hex << target.truth << '-' << target.care << ".math";
  const auto path = directory / name.str();
  if (auto existing = load_certificate(path, target)) return std::move(*existing);

  std::ostringstream generated;
  write_math_certificate(generated, n, truth, care, enumerate_four);
  auto text = generated.str();
  std::istringstream proof(text);
  const int lower = check_math_certificate(proof, &target).lower;

  fs::create_directories(directory);
  const auto stage = reserve_stage(directory);
  const auto pending = stage / "certificate.math";
  struct Cleanup {
    const fs::path& pending;
    const fs::path& stage;
    ~Cleanup() {
      std::error_code ignored;
      fs::remove(pending, ignored);
      fs::remove(stage, ignored);
    }
  } cleanup{pending, stage};
  std::ofstream output(pending, std::ios::binary);
  if (!output) throw std::runtime_error("cannot open staged mathematical certificate");
  output << text;
  output.close();
  if (!output) throw std::runtime_error("cannot finish staged mathematical certificate");

  // Publish the complete proof in one rename. If a competing publication
  // prevents this rename, use its result only after checking it.
  std::error_code error;
  fs::rename(pending, path, error);
  if (error) {
    if (auto existing = load_certificate(path, target)) return std::move(*existing);
    throw fs::filesystem_error("cannot publish mathematical certificate", pending, path, error);
  }
  return {path, std::move(text), lower, false};
}

}  // namespace synsat
