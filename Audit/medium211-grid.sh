#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookMediumReadings
open Obligations Obligations.Audit Obligations.Audit.BookMedium CurrencyClause
def test (r : CurrencyConsistency.Reading) (n k q : Nat) : List Nat :=
  let s : Sale Nat Nat Price := ⟨1,2,3,⟨n,.rubles⟩⟩
  let e : Evidence := ⟨fun _ _ => match q with
    | 0 => .missing
    | 1 => .centralBank ⟨3,1,by decide,by decide⟩
    | _ => .unquotedWithCross ⟨2,1,by decide,by decide⟩ ⟨3,1,by decide,by decide⟩,
    fun _ _ _ => .undetermined⟩
  let t : Clause := match k with
    | 0 => .rubles
    | 1 => .foreignPayment "U" .permittedByLaw {}
    | 2 => .foreignPayment "U" .undetermined {}
    | 3 => .foreignPayment "U" .contractDoesNotSurvive {}
    | 4 => .foreignPayment "U" .invalidButContractSurvivesUnperformed {}
    | 5 => .foreignDebtPaymentUnspecified "U" {}
    | _ => .equivalent (.foreignCurrency "U") {}
  match answer r s e t n 3 with
  | none => [0]
  | some (.error .foreignClauseUndetermined) => [1]
  | some (.error .contractCannotBeAssumed) => [2]
  | some (.error .rateEvidenceMissing) => [3]
  | some (.ok none) => [4]
  | some (.ok (some ⟨2,1,.perform ⟨.rubles,x⟩⟩)) => [5,x]
  | some (.ok (some ⟨2,1,.perform ⟨.foreignCurrency "U",x⟩⟩)) => [6,x]
  | _ => [99]
def main : IO Unit := do
  for r in [CurrencyConsistency.Reading.sarbash,.plenum54] do
    for n in [:101] do
      for k in [:7] do
        for q in [:3] do
          IO.println (test r n k q)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=0
for r,n,k,q in product(range(2),range(101),range(7),range(3)):
    if not n: expected=[4]
    elif k==0: expected=[5,n]
    elif k==1: expected=[6,n]
    elif k<4: expected=[k-1]
    elif not r and k in (4,5): expected=[0]
    elif not q or (not r and q==2): expected=[3]
    else: expected=[5,n*3*q]
    assert json.loads(next(results))==expected,(r,n,k,q)
    count+=1
assert not list(results)
print('medium211',count)
PY
