#!/usr/bin/env bash
set -euo pipefail

lake env git -C .lake/packages/VCVio submodule update --init --depth 1

# VCVio invokes cc directly. Its pinned wrappers explicitly cast unused results
# to void, which GCC still diagnoses. Use Clang as on macOS and keep --iofail.
clang=$(command -v clang)
tools=$(mktemp -d)
ln -s "$clang" "$tools/cc"
echo "$tools" >> "$GITHUB_PATH"
# Lake's C object traces omit the compiler and can replay cached GCC diagnostics.
# Recompile just the FFI wrappers when a project cache was restored.
rm -f .lake/packages/VCVio/.lake/build/c/*_ffi.o.trace
