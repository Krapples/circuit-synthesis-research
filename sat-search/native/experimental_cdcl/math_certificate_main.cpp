#include "math_certificate.hpp"

#include <exception>
#include <fstream>
#include <iostream>

int main(int argc, char** argv) {
  if (argc != 2) {
    std::cerr << "usage: synsat_math_check CERTIFICATE\n";
    return 2;
  }
  std::ifstream input(argv[1]);
  if (!input) {
    std::cerr << "cannot open certificate: " << argv[1] << '\n';
    return 2;
  }
  try {
    const auto bound = synsat::check_math_certificate(input);
    std::cout << "{\"verified\":true,\"n\":" << bound.target.inputs
              << ",\"truth\":\"" << std::hex << bound.target.truth
              << "\",\"care\":\"" << bound.target.care << std::dec
              << "\",\"lower_bound\":" << bound.lower << "}\n";
    return 0;
  } catch (const std::exception& error) {
    std::cerr << "invalid mathematical certificate: " << error.what() << '\n';
    return 1;
  }
}
