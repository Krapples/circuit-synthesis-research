cmake_minimum_required(VERSION 3.16)
project(synsat LANGUAGES CXX)

find_package(Threads REQUIRED)

set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

add_library(synsat_core STATIC
  cdcl/synsat.cpp
  synthesis/synthesis.cpp
  synthesis/complexity_bounds.cpp
  synthesis/constructive.cpp
  synthesis/multi_synthesis.cpp
  certificates/drup_check.cpp
  certificates/lrup_check.cpp
  certificates/cube_certificate.cpp
  certificates/math_certificate.cpp
  certificates/math_certificate_store.cpp)
set_target_properties(synsat_core PROPERTIES POSITION_INDEPENDENT_CODE ON)
target_include_directories(synsat_core PUBLIC
  ${CMAKE_CURRENT_SOURCE_DIR}/cdcl
  ${CMAKE_CURRENT_SOURCE_DIR}/synthesis
  ${CMAKE_CURRENT_SOURCE_DIR}/certificates
  ${CMAKE_CURRENT_SOURCE_DIR}/bindings)
target_link_libraries(synsat_core PUBLIC Threads::Threads)
option(SYNSAT_ENABLE_CHECKED_NPN4_BOUNDS "Use independently checked, locally generated NPN4 proof bounds" OFF)
if(SYNSAT_ENABLE_CHECKED_NPN4_BOUNDS)
  target_compile_definitions(synsat_core PRIVATE SYNSAT_ENABLE_CHECKED_NPN4_BOUNDS=1)
endif()

add_library(synsat SHARED bindings/synsat_c_api.cpp)
target_compile_definitions(synsat PRIVATE SYNSAT_BUILD_DLL)
target_link_libraries(synsat PRIVATE synsat_core)
target_include_directories(synsat PUBLIC ${CMAKE_CURRENT_SOURCE_DIR})
set_target_properties(synsat PROPERTIES WINDOWS_EXPORT_ALL_SYMBOLS ON)

add_executable(synsat_cli cdcl/main.cpp)
target_link_libraries(synsat_cli PRIVATE synsat_core)

# The standalone checker is built from its own sources only, not synsat_core.
add_executable(synsat_drup_check certificates/drup_check_main.cpp certificates/drup_check.cpp)
add_executable(synsat_lrup_check certificates/lrup_check_main.cpp certificates/lrup_check.cpp certificates/drup_check.cpp)
add_executable(synsat_cube_check certificates/cube_certificate_main.cpp certificates/cube_certificate.cpp certificates/lrup_check.cpp)
add_executable(synsat_math_check certificates/math_certificate_main.cpp certificates/math_certificate.cpp)
target_include_directories(synsat_drup_check PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/cdcl)
target_include_directories(synsat_lrup_check PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}/cdcl)

add_executable(synsat_synth_cli synthesis/synthesis_cli.cpp)
target_link_libraries(synsat_synth_cli PRIVATE synsat_core)

if(MSVC)
  target_compile_options(synsat_core PRIVATE /W4 /permissive-)
  target_compile_options(synsat PRIVATE /W4 /permissive-)
  target_compile_options(synsat_cli PRIVATE /W4 /permissive-)
  target_compile_options(synsat_synth_cli PRIVATE /W4 /permissive-)
else()
  target_compile_options(synsat_core PRIVATE -Wall -Wextra -Wpedantic)
  target_compile_options(synsat PRIVATE -Wall -Wextra -Wpedantic)
  target_compile_options(synsat_cli PRIVATE -Wall -Wextra -Wpedantic)
  target_compile_options(synsat_synth_cli PRIVATE -Wall -Wextra -Wpedantic)
endif()

include(CTest)
if(BUILD_TESTING)
  add_executable(synsat_test_witness_library tests/test_witness_library.cpp)
  target_link_libraries(synsat_test_witness_library PRIVATE synsat_core)
  add_test(NAME synsat_witness_library COMMAND synsat_test_witness_library)

  add_executable(synsat_test_solver_options tests/test_solver_options.cpp)
  target_link_libraries(synsat_test_solver_options PRIVATE synsat_core)
  add_test(NAME synsat_solver_options COMMAND synsat_test_solver_options)

  add_executable(synsat_test_math_certificate tests/test_math_certificate.cpp)
  target_link_libraries(synsat_test_math_certificate PRIVATE synsat_core)
  add_test(NAME synsat_math_certificate COMMAND synsat_test_math_certificate)

  add_executable(synsat_test_multi tests/test_multi_synthesis.cpp)
  target_link_libraries(synsat_test_multi PRIVATE synsat_core)
  add_test(NAME synsat_multi COMMAND synsat_test_multi)
endif()
