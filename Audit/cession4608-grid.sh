#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimCessionTests
open Obligations.Audit Obligations.Audit.BookClaimCession
open BookClaimCessionTests (buyer)
open BookUnified (ledger105)
def letter (i day : Nat) : Letter :=
  let m := BookLetters.msg (deal buyer) day (i != 1 && i != 2)
  match i with
  | 1 => m
  | 2 => {m with confirmed := some ⟨12,0⟩}
  | 3 => {m with sender := "other"}
  | 4 => {m with delivery := .unproved}
  | 5 => {m with identifiesScope := false}
  | 6 => {m with delivery := .notDelivered}
  | 7 => {m with right := "other"}
  | _ => m
def main : IO Unit := do
  let parties := [ledger105.beneficiary,buyer,"other"]
  for i in [:8] do
    for day in [10,11,12,13] do
      for a in parties do
        for b in parties do
          for x in [0,29,261,290] do
            for y in [0,29,261,290] do
              let rs := [{BookPointLinks.sample 1 x 11 11 with recipient := a},
                {BookPointLinks.sample 2 y 12 12 with recipient := b}]
              let ok := rs.all fun r => address buyer (letter i day) r.whenPaid == some r.recipient
              let z := BookRemit.bound .all (fun _ => 0) (lots rs)
              IO.println s!"{ok} {z} {BookPointLinks.paid direct rs}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys
from itertools import product
from pathlib import Path
data=iter(Path(sys.argv[1]).read_text().splitlines())
def recipient(i,day,t):
    if i==4:return None
    if i>=3 or t<day:return 0
    if i==1 or (i==2 and t<12):return None
    return 1
yes=total=0
values=(0,29,261,290)
for i,d,a,b,x,y in product(range(8),range(10,14),range(3),range(3),values,values):
    ok=(a,b)==(recipient(i,d,11),recipient(i,d,12))
    due=x*(a==0)+y*(b==0)
    assert next(data)==f'{ok} {due} {x+y-due}'.lower(),(i,d,a,b,x,y)
    yes+=ok
    total+=1
assert next(data,None) is None
print("cession4608",total,"accepted",yes,"excluded",total-yes)
PY
