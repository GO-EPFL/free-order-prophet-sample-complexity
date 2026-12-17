#!/bin/sh
# Run from the repository root.
set -eu
export LEAN_NUM_THREADS=1
lake env python3 scripts/ci-build.py all
lake env lean --run scripts/CheckAxioms.lean
lake env lean scripts/Lower.lean
lake env lean scripts/Headline.lean
