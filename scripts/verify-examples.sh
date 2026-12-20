#!/usr/bin/env bash
# Compile and run the canonical readme/SKILL examples used by scripts/verify-examples.sh.
set -euo pipefail

cd "$(dirname "$0")/.."
cabal build all
cabal exec -- runghc --ghc-arg=-package --ghc-arg=circuits scripts/VerifyExamples.hs
