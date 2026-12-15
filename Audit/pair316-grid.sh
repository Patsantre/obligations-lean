#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPairTests
open Obligations.IndependentGuarantee Obligations.Audit.BookPair

def person (i : Nat) := if i == 0 then "фонд" else toString i
def path (i : Nat) : List (String × String) := Id.run do
  let mut last := 0
  let mut xs := []
  for j in [:4] do
    let dest := (last+1+i/3^j%3)%4
    xs := xs ++ [(person last,person dest)]
    last := dest
  return xs

def main : IO Unit := do
  for i in [:81] do
    let h := history ((path i).map (fun (x,y) => move x y))
    for j in [:81] do
      let ds := ((path j).zip (List.range 4)).map (fun ((x,y),k) => deal (toString k) x y)
      for n in [1:5] do
        let actual := ds.take n
        let single := passed g .withoutConsent ⟨14,2⟩ h "фонд" actual
        let result := report g .withoutConsent ⟨14,2⟩ h "фонд" actual
        match result with
        | .error _ => throw (IO.userError "unexpected history failure")
        | .ok r => IO.println ((if single then 2 else 0)+(if r = .confirmed then 1 else 0))
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
from itertools import combinations
def path(i):
    x=0
    for _ in range(4):
        y=(x+1+i%3)%4
        yield (x,y)
        x,i=y,i//3
paths=[tuple(path(i)) for i in range(81)]
count=extra=ok=0
for hist,deals,n in product(paths,paths,range(1,5)):
    q=deals[:n]
    singles=set(q)<=set(hist)
    shared=q in combinations(hist,n)
    assert int(next(results))==2*singles+shared,(hist,q)
    count+=1
    extra+=singles and not shared
    ok+=shared
assert not list(results)
print(count,"checked,",ok,"confirmed,",extra,"individually accepted only")
PY
