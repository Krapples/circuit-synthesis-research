cmake_minimum_required(VERSION 3.16)
project(synsat LANGUAGES CXX)

set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

add_library(synsat_core STATIC synsat.cpp synthesis.cpp)
set_target_properties(synsat_core PROPERTIES POSITION_INDEPENDENT_CODE ON)
target_include_directories(synsat_core PUBLIC ${CMAKE_CURRENT_SOURCE_DIR})

add_library(synsat SHARED synsat_c_api.cpp)
target_compile_definitions(synsat PRIVATE SYNSAT_BUILD_DLL)
target_link_libraries(synsat PRIVATE synsat_core)
target_include_directories(synsat PUBLIC ${CMAKE_CURRENT_SOURCE_DIR})
set_target_properties(synsat PROPERTIES WINDOWS_EXPORT_ALL_SYMBOLS ON)

add_executable(synsat_cli main.cpp)
target_link_libraries(synsat_cli PRIVATE synsat_core)

add_executable(synsat_synth_cli synthesis_cli.cpp)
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
