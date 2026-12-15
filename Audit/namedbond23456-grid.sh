#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookNamedBondComplete
open Obligations Obligations.Audit Surety BookNamedBond BookChoiceGroups BookFill
open BookFill.ChargeTests (ordinary)
open BookPrioritySheet (clear permitted)
open BookRemedyRegister (exampleFile)

def checkBundle (x : Paper) (y : Paper) (other : Bool) (delta : Int) :=
  BookNamedBond.passes delta (exampleFile 6) none Bill single [] [] (clear,x)
    [(if other then permitted else clear,y)]

def trial (r : Route) (f : DemandFacts) :=
  (heard (reroute r f) ordinary).toOption.getD 9999

def code (p : Paper) : Nat :=
  match amount p with
  | .ok n => n
  | .error .partiesCoincide => 8001
  | .error .noAgreement => 8002
  | .error .invalidWriting => 8003
  | .error .statutoryFactsMissing => 8004
  | .error _ => 9999

def main : IO Unit := do
  let names := ["Д","К","П","Р"]
  let forms := [Formation.notAgreed,.oralAgreement,.writtenAgreement,.writtenOfferAccepted,.byLaw false,.byLaw true]
  let times := [0,1,2,3,1000]
  for d in names do
    for c in names do
      for n in names do
        for k in ["поставка","прочее"] do
          for f in forms do
            for t in times do
              let p : Paper := ⟨d,c,n,k,f,t⟩
              IO.println s!"{code p} {(usable p).toNat} {(checkBundle p p false 15).toNat}"
  for r in [Reply.notRequested,.pending,.refused,.reasonableTimeExpired] do
    for met in [false,true] do
      for j in List.range 2002 do
        let f : DemandFacts := ⟨r,j,met⟩
        IO.println s!"{trial .solidary f} {trial .subsidiary f} {trial .agreedOrder f} {Route.subsidiary.available f 2000}"
  let papers := forms.bind (fun f => times.map (reference f))
  for x in papers do
    for y in papers do
      for other in [false,true] do
        for delta in ([30,31] : List Int) do
          IO.println (checkBundle x y other delta).toNat
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product, permutations
import sys
rows=iter(open(sys.argv[1]))
times=[0,1,2,3,1000]
def read():
    return list(map(int,next(rows).split()))
count=eligible=mistaken=hidden=pairs=0
for d,c,n,k,f,t in product(range(4),range(4),range(4),range(2),range(6),times):
    if len({d,c,n})!=3:
        code=8001
    elif f in [0,1,4]:
        code={0:8002,1:8003,4:8004}[f]
    else:
        code=1500 if (d,c,k)==(0,1,0) and t<=2 else 0
    ok=int(code==1500 and n==2)
    got=read()
    assert got==[code,ok,ok],(got,d,c,n,k,f,t)
    eligible+=ok
    mistaken+=code==1500 and not ok
    count+=1
for r,met,j in product(range(4),range(2),range(2002)):
    gross=max(0,2000-j) if r in (2,3) else 0
    expected=[1500,min(gross,1500),1500*met,gross]
    got=read()
    assert got==expected,(got,r,met,j)
    hidden+=gross!=2000 and got[0]==got[1]
    count+=1
for (f,t),(g,u),other,delta in product(list(product(range(6),times)),list(product(range(6),times)),range(2),(30,31)):
    ok=int(f in (2,3,5) and g in (2,3,5) and max(t,u)<=2 and not other and delta<=30)
    assert read()==[ok],(f,t,g,u,other,delta)
    pairs+=ok
    count+=1
assert next(rows,None) is None and count==23456
print("namedbond23456",count,eligible,mistaken,hidden,pairs)
PY
