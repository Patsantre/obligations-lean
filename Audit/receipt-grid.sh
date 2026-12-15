#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookReceiptTests
open Obligations.ProperRecipient Obligations.Audit.BookReceipt
def auth : List Authority := [.authorized,.unauthorized,
  .formerPower false .knew,.formerPower false .shouldHaveKnown,
  .formerPower false .neitherKnewNorShouldHaveKnown,
  .formerPower true .knew,.formerPower true .shouldHaveKnown,
  .formerPower true .neitherKnewNorShouldHaveKnown]
def main : IO Unit := do
  for a in auth do
    for b in [false,true] do
      for x in [:9] do
        for y in [:9] do
          if h : x+y ≤ 8 then
            let r : Route := ⟨⟨2,8⟩,a,[⟨4,x⟩,⟨2,y⟩],by simpa [total] using h, by simp [List.forall_mem_cons]⟩
            for day in [:6] do
              IO.println (match report r day (person b) with | none => "?" | some n => toString n)
  for b in [ShownBasis.creditorInPerson,.assertionOnly,.simplePaperFromAgent,
      .paperDirectFromCreditor,.authorizedInContract,.legallyEstablishedAuthority,
      .authorityFromCircumstances,.otherStatutoryExceptionWithProof] do
    for mode in [Procedure.statutory,.agreedChannel] do
      for g in [false,true] do
        for i in [none,some 2] do
          for c in [none,some 3] do
            for n in [none,some 4] do
              for z in [none,some 5] do
                let p : Presentation := ⟨b,i,g,mode,c,n,z⟩
                for d in [:7] do
                  IO.println s!"{p.proofOutstanding d} {p.mayAskForNotarialProofUnder312_2 d} {p.waitExcused d (some 1) true}"
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product
from pathlib import Path
import sys
results = iter(Path(sys.argv[1]).read_text().splitlines())
count = 0
for a,b,x,y,d in product(range(8),range(2),range(9),range(9),range(6)):
    if x+y > 8: continue
    paid = y*(d>=2) + x*(d>=4)
    if d < 2: expected = "0"
    elif b or a in (0,7) or paid==8: expected = "8"
    elif a == 4: expected = "?"
    else: expected = str(paid)
    actual = next(results)
    assert actual == expected, (a,b,x,y,d,expected,actual)
    count += 1
checks = 0
for b,mode,g,i,c,n,z,d in product(range(8),*([range(2)]*6),range(7)):
    confirmed = (c and d>=3) or (n and d>=4)
    authority = (z and d>=5) if mode else confirmed
    special = b == 2 and not authority
    need = special or bool(g and (not (i and d>=2) or (b==1 and not confirmed)))
    expected = f"{need} {special and not mode} {need and d>=1}".lower()
    actual = next(results)
    assert actual == expected, (b,mode,g,i,c,n,z,d,expected,actual)
    checks += 1
assert next(results,None) is None
print('receipts',count,'proof',checks)
PY
