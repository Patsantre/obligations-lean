#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookCloseCutsComplete
open Obligations Obligations.Audit IndependentGuarantee BookCloseCuts BookPauseCuts

def main : IO Unit := do
  for n in [:24] do
    for a in [:25] do
      for k in [:9] do
        IO.println s!"{reimburse true 17 n a k} {reimburse false 17 n a k} {remainder n}"
  for i in [:4] do
    for j in [:5] do
      for u in [:3] do
        let x : BookCap.Line := ⟨i,j,u⟩
        for room in [:10] do
          for loss in [:14] do
            for total in [:28] do
              IO.println (if accept loss room total x then 1 else 0)
  for n in [9,17,18] do
    for a in [0,17,18] do
      for f in [paid n,ordered n] do
        match checkedRecovery f a with
        | .ok z => IO.println z
        | .error (.caseData .orderOfPayment) => IO.println 91
        | _ => IO.println 92
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=passed=0
def test(*wanted):
    global count
    got=tuple(map(int,next(rows).split()))
    assert got==wanted,(count,got,wanted)
    count+=1
for n,a,k in itertools.product(range(24),range(25),range(9)):
    proper=sum(t<=17 for t in range(1,n+1))
    extra=sum(t>17 and (t<=a or t-17<=k) for t in range(1,n+1))
    test(proper+extra,extra,17-proper)
for i,j,u,room,loss,total in itertools.product(*map(range,[4,5,3,10,14,28])):
    gross=i+max(0,j-i)+u
    allowed=any(p==loss and total==17+min(room,gross) for p in range(18)
        if 0<=p-2<=12 and 0<=p-6<=5)
    test(int(allowed))
    passed+=allowed
for n,a,ordered in itertools.product([9,17,18],[0,17,18],[False,True]):
    test(91 if a and not ordered else sum(t<=17 or t<=a for t in range(1,n+1)))
assert next(rows,None) is None and count==240618 and passed==3600
print('closecuts',count,passed)
PY
