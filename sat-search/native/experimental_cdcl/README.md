# SynSat compatibility entry

The SynSat implementation and supported build instructions live in the normative
[synsat/README.md](../../../synsat/README.md). This directory contains no solver implementation
and no independent build options. Its small CMake entry delegates to the maintained project and
exists only to support lease-bound runners that still expect the historical `build/Release`
executable path. Historical implementation notes are in
[archive/synsat/](../../../archive/synsat/).
