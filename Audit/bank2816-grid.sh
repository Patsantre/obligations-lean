#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRevisitTest
open Obligations.Audit Obligations.Audit.BookRevisit Obligations.Audit.ReturnCapacity
def showP (o : Option (List (Posting String))) : String :=
  match o with
  | none => "x"
  | some p => s!"{used p ⟨15,1⟩ "т"},{used p ⟨17,1⟩ "т"},{used p ⟨18,1⟩ "д"},{used p ⟨18,1⟩ "е"}"
def main : IO Unit := do
  for n in List.range 32 do
    for m in List.range 22 do
      let before := archive n m 19
      let mid := archive n m 20
      let all := archive n m 21
      let keep := fun _ : String => true
      let at19 := showP (reconsider loans before protect prior)
      let at20 := showP (reconsider loans mid protect prior)
      let at21 := showP (reconsider loans all protect prior)
      let via := showP (follow loans all protect [mid] prior)
      let locked := showP (reconsider loans all keep prior)
      for mode in [BookCoercion.Reading.author,.hypotheticalOrder] do
        for date in [false,true] do
          IO.println s!"{at19} {at20} {at21} {via} {locked} {BookPayers.full mode date loans all}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
rows=iter(open(sys.argv[1]))
tested=kept=changed=invalid=different=0
def valid(n,m):
    return {f"410,420,{i},{25-i}" for i in range(26) if i+n<=30 and 25-i+m<=20}
original="410,420,25,0"
for n,m,mode,date in product(range(32),range(22),range(2),range(2)):
    a,b,c,d,e,f=next(rows).split()
    middle=valid(n,0)
    end=valid(n,m)
    assert a==original and b in (middle or {"x"})
    assert c in (end or {"x"}) and d in (end or {"x"})
    assert e==(original if original in end else 'x')
    assert f==str(bool(end)).lower(),(n,m,mode,date,f,end)
    if original in middle: assert b==original
    if original in end: assert c==original
    if b in end: assert d==b
    tested+=1
    kept+=original in end
    changed+=bool(end) and original not in end
    invalid+=not end
    different+=c!=d
assert next(rows,None) is None and tested==kept+changed+invalid==2816 and different>0
print('bank2816',tested,kept,changed,invalid,different)
PY
