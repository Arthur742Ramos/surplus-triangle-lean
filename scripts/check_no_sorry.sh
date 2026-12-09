#!/usr/bin/env bash
# Fails if any source file contains `sorry`, `admit`, or declares a new axiom.
set -euo pipefail
cd "$(dirname "$0")/.."
if grep -rnwE 'sorry|admit|axiom' SurplusTriangle SurplusTriangle.lean SurplusTriangleTest SurplusTriangleTest.lean --include='*.lean' \
   | grep -vE '^\S+:[0-9]+:\s*(--|/-|\*)' | grep -vE 'depends on axioms|#print axioms|Axiom audit|axiom set|custom axioms|axioms `'; then
  echo "found forbidden token" >&2; exit 1
fi
echo "ok: no sorry/admit/axiom declarations"
