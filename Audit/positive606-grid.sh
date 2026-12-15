#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPositiveFamily
import Audit.BookSemanticTests
open Obligations Obligations.Audit BookFill.Intake BookPositive
def main : IO Unit := do
  for due in [2,3,4] do
    for cap in [0,55,150,190] do
      for expiry in [ClaimTransfer.Statutory.Evidence.decided false ⟨3,0⟩,.decided true ⟨3,0⟩,.pending,.decided false ⟨4,7⟩,.decided true ⟨4,6⟩] do
        let m := claim due cap expiry
        let r := BookCashOffsetTests.post m .sarbash2016
        let out := r.toOption.join.getD BookCashOffsetTests.barred
        for corrupt in [false,true] do
          for lock in [false,true] do
            for conflict in [false,true] do
              let zs := fun x : Bool =>
                let z := Examples.paperwork (15,x)
                let y := if conflict && x then {z with difference := some 18} else z
                applyFile y ⟨m.other,m.notice,if corrupt && x then {out with holder := "different"} else out⟩
              let ok := BookPositive.check zs (fun _ => lock) (fun _ => 0) (fun _ => BookSetoffIntake.evidence) [false,true]
              let status := match r with
                | .ok (some _) => s!"{out.applied} {out.holderRemaining}"
                | .error (.history (.factNeeded "зачёт")) => "pending"
                | _ => "unexpected"
              IO.println s!"{status} {ok}"
              if ok then
                let a := BookSemantic.sample .author [BookUnified.firstRecord]
                let checkD := checkLedger zs (fun _ => lock) (fun _ => 0) (fun _ => BookSetoffIntake.evidence) a
                for d in [14,15,20,25,26] do
                  IO.println (checkD d [false,true])
                let f := (zs false).fin
                IO.println (onTime ⟨4,5⟩ 2000 f)
                IO.println (onTime ⟨4,6⟩ 2000 f)
                IO.println (onTime ⟨4,6⟩ 2001 f)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
n=passed=positive=0
for due,cap,e,c,l,b in product([2,3,4],[0,55,150,190],range(5),range(2),range(2),range(2)):
    material=due<=3 and cap>0
    missing=material and e in (2,3)
    used=min(cap,150) if material and e==0 else 0
    status='pending' if missing else f'{used} {700-used}'
    ok=not (missing or c or l or b)
    row=next(results).strip()
    assert row==status+' '+str(ok).lower(),(due,cap,e,c,l,b,row,status,ok)
    if ok:
        for d in [14,15,20,25,26]:
            assert next(results).strip()==str(15<=d<=25).lower(),(due,cap,e,d)
        assert [next(results).strip() for _ in range(3)]==['false','true','false']
    n+=1
    passed+=ok
    positive+=ok and used>0
assert next(results,None) is None
print('positive606',n,'passed',passed,'positive',positive,'ledger',passed*5,'cutoff_or_amount',passed*3)
PY
