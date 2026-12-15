#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookEarlySaleTests
open Obligations.Audit BookEarlySale BookReadings
open Obligations
def main : IO Unit := do
  for k in [0:3001] do
    for ok in [false,true] do
      let e : Edit := ⟨1100+k,ok,by omega⟩
      let a := (assess e).toOption.getD {}
      let q := bill e a
      let h := BookSanctions.hearing q
      let f := BookSanctions.file q
      let t ← IO.ofExcept ((h.readWithTariff (BookSanctions.tariff q) f).mapError (fun _ => "tariff"))
      let p := (account e).price f {} cutDay cutDay
      let v := CourtInterestSettlement.jointBalances h f t (account e) {} q.terms.relation
      let other := {account e with rounding := .agreedHalfUp}
      let alt ← IO.ofExcept ((CourtInterestSettlement.jointBalances h f t other {} q.terms.relation).mapError (fun _ => "agreed"))
      let alternate := s!"{alt.interest} {alt.penalty} {alt.damages} {alt.total}"
      match assess e,p,v with
      | .error .rounding,.error .rounding,.error _ => IO.println s!"{alternate} {t} gap"
      | .ok b,.ok r,.ok d =>
        if r.accrued != b || r.awarded != b.amount then throw (IO.userError "price")
        IO.println s!"{alternate} {t} {b.amount} {d.interest} {d.penalty} {d.damages} {d.total}"
      | _,_,_ => throw (IO.userError s!"inconsistent {k}")
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
from fractions import Fraction
exact=gap=0
for k,ok in product(range(3001),[False,True]):
    v=sum(Fraction(value*3650,365*10000) for value in (2000,1000,k))
    if v.denominator==1:
        exact+=1
        want=f'16 {v} {v} 16 {max(0,20-16-v)} {max(20,16+v)}'
    else:
        gap+=1
        want='16 gap'
    rounded=int(v+Fraction(1,2))
    want=f'{rounded} 16 {max(0,20-16-rounded)} {max(20,16+rounded)} '+want
    got=next(rows)
    assert got==want,(k,ok,got,want)
assert next(rows,None) is None and exact==8 and gap==5994
print('earlyinterest6002',exact,gap)
PY
