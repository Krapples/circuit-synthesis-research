#include "cube_certificate.hpp"

#include <fstream>
#include <iostream>
#include <stdexcept>

int main(int argc, char** argv) {
  if (argc != 2) {
    std::cerr << "usage: synsat_cube_check CUBE_LRUP_FILE\n";
    return 2;
  }
  try {
    std::ifstream proof(argv[1], std::ios::binary);
    if (!proof) throw std::runtime_error("cannot open cube LRUP proof");
    const auto count = synsat::check_cube_lrup(proof);
    std::cout << "{\"verified\":true,\"covered_cubes\":" << count << "}\n";
    return 0;
  } catch (const std::exception& error) {
    std::cerr << "error: " << error.what() << '\n';
    return 1;
  }
}
