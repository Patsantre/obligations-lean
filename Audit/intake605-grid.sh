#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSetoffIntakeDiagnosis
open Obligations Obligations.Audit
open BookSetoffIntake BookFill.Intake
def resultAt (i : Nat) :=
  match i with
  | 0 => BookCashOffsetTests.barred
  | 1 => changed
  | 2 => BookCashOffsetTests.primary
  | 3 => {BookCashOffsetTests.barred with holder := "different"}
  | 4 => {BookCashOffsetTests.barred with retained := 2001}
  | _ => {BookCashOffsetTests.barred with ledger := {BookCashOffsetTests.barred.ledger with asOf := ⟨5,0⟩}}
def fileAt (i : Nat) := if i == 1 then altered else evidence
def main : IO Unit := do
  for i in [:6] do
    for j in [:6] do
      for a in [:2] do
        for b in [:2] do
          for shared in [false,true] do
            for lock in [false,true] do
              for conflict in [false,true] do
                let zs := fun x : Bool =>
                  let z := Examples.paperwork (15,x)
                  let y := if conflict && x then {z with difference := some 18} else z
                  BookSetoffIntake.replace y (resultAt (if x then j else i))
                let files := fun x : Bool => fileAt (if x then b else a)
                let keys := fun x : Bool => x && !shared
                let v := check zs (fun _ => lock) keys files [false,true]
                let p := (inspect (zs false).fin (files false)).isNone
                let q := (inspect (zs true).fin (files true)).isNone
                let detail := match diagnose zs (fun _ => lock) keys files [false,true] with
                  | none => "ok"
                  | some (.document x .mismatch) => if x then "second" else "first"
                  | some (.conflict false true) => "version"
                  | some (.catalog _ _) => "catalog"
                  | _ => "unexpected"
                IO.println s!"{p} {q} {v} {detail}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
n=passed=clash=bad=prior=0
for i,j,a,b,shared,lock,conflict in product(range(6),range(6),range(2),range(2),range(2),range(2),range(2)):
    p=i==a
    q=j==b
    good=p and q and (not shared or i==j) and not lock and not conflict
    reason='first' if not p else 'second' if not q else 'version' if shared and i!=j else 'catalog' if lock or conflict else 'ok'
    actual=next(results).strip()
    assert actual==' '.join(str(x).lower() for x in (p,q,good))+" "+reason,(i,j,a,b,shared,lock,conflict,actual)
    n+=1
    if not p or not q:bad+=1
    elif shared and i!=j:clash+=1
    elif lock or conflict:prior+=1
    else:passed+=1
assert next(results,None) is None
print('intake605',n,'passed',passed,'local',bad,'version',clash,'court_or_bank',prior)
PY
