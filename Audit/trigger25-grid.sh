#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookTriggerTests
open Obligations.ConditionalPerformance
open Obligations.PerformanceTerm
open Obligations.Audit.BookTrigger

def acts : List Trigger :=
  [⟨some 1,some ⟨2,none⟩⟩,⟨some 2,none⟩,⟨none,some ⟨3,some 1⟩⟩,⟨some 3,none⟩]

def slots := [(1,1),(1,2),(2,1),(2,2),(3,2),(3,3)]

def value (x k : Nat) : Status :=
  match x % 4 with
  | 0 => .waiting
  | 1 => .evidenceMissing
  | 2 => .failed
  | _ => .met k

def main : IO Unit := do
  for m in [:16] do
    let xs := (acts.zip (List.range 4)).filterMap fun p =>
      if m / 2^p.2 % 2 == 1 then some p.1 else none
    for code in [:4096] do
      let rs := (slots.zip (List.range 6)).map fun p =>
        Request.mk p.1.1 p.1.2 (value (code / 4^p.2) p.1.2)
      IO.println (if check xs rs then 1 else 0)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
slots=[(1,1),(1,2),(2,1),(2,2),(3,2),(3,3)]
records=[(d,k) for d in range(1,4) for k in range(1,d+1)]
total=ok=pair=0
for m in range(16):
    def status(day,last,fs):
        actions=[1 if day<2 else None,2,1 if day>=3 else None,3]
        if any(m>>i&1 and d and d<=min(day,last) for i,d in enumerate(actions)):return 2
        if day<last:return 0
        if any(d<=day and k>=last for d,k in fs):return 3
        return 1
    allowed=set()
    for chosen in product([0,1],repeat=len(records)):
        fs=[r for r,use in zip(records,chosen) if use]
        allowed.add(tuple(status(day,last,fs) for day,last in slots))
    for rev in product(range(4),repeat=6):
        seq=rev[::-1]
        answer=int(next(results))
        assert answer==(seq in allowed),(m,seq)
        if not answer and all(any(v[i]==seq[i] for v in allowed) for i in range(6)):
            assert any(all((v[i],v[j])!=(seq[i],seq[j]) for v in allowed)
                       for i in range(6) for j in range(i))
            pair+=1
        total+=1
        ok+=answer
assert next(results,None) is None
print('batches',total,'consistent',ok,'pair-only conflicts',pair,'individual conflicts',total-ok-pair)
PY
