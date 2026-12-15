#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookReleaseKindTests
open Obligations.Audit.BookReleaseKind
def main : IO Unit := do
  for a in [:3] do
    for b in [:3] do
      for c in [:3] do
        for d in [:3] do
          let code := match run [a,b,c,d] with
            | .ok .retained => 0
            | .error _ => 1
            | .ok (.released _) => 2
          IO.println code
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for xs in product(range(3),repeat=4): assert int(next(results))==max(xs)
assert not list(results)
print('81 four-ground reviews')
PY
