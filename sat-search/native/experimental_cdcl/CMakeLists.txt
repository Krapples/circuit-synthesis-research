cmake_minimum_required(VERSION 3.20)
project(SynSatLegacyBuildEntry LANGUAGES CXX)

# Compatibility build entry for lease-bound historical runners. The maintained
# implementation and all target definitions live in the repository-root synsat/ project.
set(CMAKE_RUNTIME_OUTPUT_DIRECTORY "${CMAKE_BINARY_DIR}/$<CONFIG>")
add_subdirectory("${CMAKE_CURRENT_LIST_DIR}/../../../synsat"
                 "${CMAKE_CURRENT_BINARY_DIR}/canonical-synsat")
