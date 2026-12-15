#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookTermRegisterComplete
open Obligations Obligations.Audit PerformanceTerm BookTermRegister
open BookRemedyRegister (exampleFile)
open BookChoiceGroups (Bill single)

def showB (p : Branch) : String :=
  let a := match p.1 with
  | .awaitingEvent => "E"
  | .awaitingDemand => "D"
  | .determined w => s!"{w.first}-{w.last}"
  s!"{a}/{p.2.toNat}"

def main : IO Unit := do
  for cal in [[],[1],[4],[2,3],[9,10],[11,12],pause,pause.drop 1] do
   for n in [1,299,300,999,1000,1001,1500,1501] do
    for delivery in [UnilateralExercise.Delivery.undelivered,.received 0,.received 5,.deemedDelivered 6] do
     for p in [Allowance.immediate,generalDemand,loanDemand] do
      for disputed in [false,true] do
       for off in [false,true] do
        for a in [Allowance.immediate,generalDemand] do
         let u := if disputed then BookReceiveRegister.former else BookReceiveRegister.base
         let v : Version := ⟨max n 1,by omega,⟨cal⟩,a,2,delivery,p,3,off⟩
         let x : Case := ((BookReceiveRegister.sample u,BookThirdRegister.one.2),v)
         let w := changePeriod x loanDemand
         let ok := check 15 (exampleFile 6) none Bill single [] [] x [w] true (12,15) none
         IO.println s!"{(fits v).toNat} {(agree x w).toNat} {ok.toNat}"
         for d in [0,1,2,3,4,5,6,7,35,100] do
          let e := result x d
          IO.println s!"{showB e.1} {showB e.2.1} {showB e.2.2}"

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
total=matches=admitted=gaps=0
for c,n,k,p,b,off,a in itertools.product(
    [[],[1],[4],[2,3],[9,10],[11,12],range(12,35),range(13,35)],
    [1,299,300,999,1000,1001,1500,1501],[None,0,5,6],[0,7,30],[0,1],[0,1],[0,7]):
 def end(t):
    while t in c:t+=1
    return t
 def window(t,length):
    return f'{t+1}-{end(t+length)}' if length else f'{t}-{t}'
 fit=1 not in c and 4 not in c
 same=k is None or window(k,p)==window(k,30)
 flags=list(map(int,next(rows).split()))
 assert flags==[fit,same,fit and same],(c,n,k,p,b,off,a,flags,fit,same)
 matches+=same
 admitted+=fit and same
 for d in [0,1,2,3,4,5,6,7,35,100]:
    def branch(w):
        money=0
        for t,amount in ([(2,1500)] if b and w else [(3,1000),(4,500)]):
            if t<=d:money+=amount
            if money>=n:return window(t,a)+'/0'
        return 'E/'+str(int(d>end(2)))
    demand=window(k,p)+'/0' if k is not None and k<=d else 'D/'+str(int(d>3 and not off))
    expected=[branch(False),branch(True),demand]
    actual=next(rows).split()
    assert actual==expected,(c,n,k,p,b,off,a,d,expected,actual)
    gaps+=actual[0]!=actual[1]
    total+=1
assert total==61440 and not list(rows)
print('termregister61440',total,matches,admitted,gaps)
PY
