#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDispatchCutsComplete
open Obligations Obligations.Audit IndependentGuarantee BookPairCuts BookDispatchCuts

def main : IO Unit := do
  for i in [:4] do
    let m := match i with
      | 0 => Mode.send
      | 1 => .hand
      | 2 => .waitReceipt
      | _ => .draft
    for t in [:24] do
      let f := casesAt m t
      let state := match scan f with
        | .ready => 0
        | .badOrder => 1
        | .notOpen => 2
      let reason := match f.stateAt ⟨15,3⟩ with
        | .ok _ => 0
        | .error .chronology => 1
        | .error (.assignment .futureRight) => 2
        | _ => 3
      unless reason == state do throw (IO.userError s!"{i} {t} {reason} {state}")
      for j in [:24] do
        for who in [0,3] do
          let ans := match collect f who j with
            | .error .chronology => 996
            | other => display other
          IO.println s!"{i} {t} {j} {who} {state} {ans}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
counts=[0]*4
masked=0
for args in itertools.product(range(4),range(24),range(24),(0,3)):
    i,t,j,who=args
    status=1 if i==3 or t>3 else 2 if i==2 else 0
    if i>=2 or j<t:v=0
    elif status==1:v=996
    elif j==3:v=999
    else:v=317 if who==(0 if j<3 else 3) else 0
    actual=tuple(map(int,next(rows).split()))
    assert actual==args+(status,v),(args,actual,status,v)
    counts[[0,317,996,999].index(v)]+=1
    masked+=status==1 and v==0
assert next(rows,None) is None
print('dispatchcuts',sum(counts),*counts,masked)
PY
