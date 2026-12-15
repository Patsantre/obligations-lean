#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookLodgeScaleComplete
open Obligations Obligations.Audit BookLodgeClaims BookLodgeTrace BookImpute Deposit
open BookLodgeScale BookSeller
open BookEarlySale (decrease fractional)
def code : BookLodgeScale.Problem → String
  | .excessCredit => "credit"
  | .sanctions => "sanctions"
  | .absent => "absent"
  | .seller => "seller"
  | .early => "early"
  | .noAmount => "zero"
  | .basis => "basis"
  | .history => "history"
  | .cut => "cut"
  | .missing .receipt => "receipt"
  | .missing .promptness => "promptness"
  | .missing .security => "security"
  | .missing .timing => "timing"
  | .missing .conflictingRules => "conflict"
  | .exceedsTotal => "total"
  | .exceedsDirection => "direction"

def main : IO Unit := do
  let base := BookLodgeScale.equal
  let back : Rows := [(9,.debtorAsks),(10,.refundDebtor)]
  let cashes := [0,400,550,551,749,750,899,900]
  let orders := [base,firstFree,secondFree,message base .first (some true),
    message base .second (some true),message base .first none,
    {base with timing := none},message base .first (some false)]
  for a in [0:3] do
    let x := if a == 2 then {exampleClaim with actual := 2^96+160} else exampleClaim
    for i in [0:8] do
      let p := orders.getD i base
      let c := cashes.getD i 0
      for n in [0:293] do
        let f := sampleFile n (if a == 1 then back else [])
        let k := n%151
        match inspect true x decrease c k f p, solve true x decrease c k f p with
        | .error e,none => IO.println (code e)
        | .ok m,some ans =>
          if m != ans.multiplier then throw (IO.userError "scale")
          let tag := match ans.category with
            | .unchanged => "U"
            | .revise => "R"
            | .paid => "P"
            | .absent => "A"
          let r := ans.result
          IO.println s!"{m} {tag} {r.posted.first} {r.posted.second} {r.due.first} {r.due.second}"
        | _,_ => throw (IO.userError "contradiction")
  for c in cashes do
    for xs in [[],back] do
      for t in [Target.mk .revise ⟨2190,2044⟩ 29 (by decide),⟨.revise,⟨12,280⟩,2,by decide⟩,
                ⟨.revise,⟨150,140⟩,1,by decide⟩,⟨.paid,⟨150,140⟩,1,by decide⟩] do
        let v := query true exampleClaim decrease c (sampleFile 144 xs) t (variants base .first)
        IO.println (if v.2 then "all" else if v.1 then "some" else "never")
  let f := sampleFile 1 []
  let run := inspect true exampleClaim decrease 0 0
  for v in [inspect true exampleClaim decrease 0 151 f base,inspect true exampleClaim fractional 0 0 f base,
      inspect true exampleClaim decrease 1000 0 f base,inspect false exampleClaim decrease 0 0 f base,
      run {f with lodged := 7} base,run {f with principal := 0} base,
      run {f with basis := .jointEscrowApplication} base,run (sampleFile 1 [(9,.payCreditor)]) base,
      run (sampleFile 1 [(11,.notifyCreditor)]) base,run f (message base .first none),
      run f {base with notice := .sent .oral .first (some true) .unclear},
      run f {base with secured := fun _ => none},run f {base with timing := none},
      run f {base with special := .contested},run (sampleFile 291 []) base,
      run (sampleFile 151 []) (message base .first (some true))] do
    match v with
    | .ok _ => throw (IO.userError "unexpected success")
    | .error err => IO.println (code err)
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
from fractions import Fraction
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
cash=[0,400,550,551,749,750,899,900]
def tag(c,k):
    return 'P' if c+k>=900 else 'U' if k+max(400,c)==550 else 'R'
ok=fine=0
for a,i,n in product(range(3),range(8),range(293)):
    y=2**96 if a==2 else 140
    if n==0: expected='zero'
    elif i==5: expected='receipt'
    elif i==6: expected='timing'
    elif n>150+y: expected='total'
    elif (i==3 and n>150) or (i==4 and n>y):expected='direction'
    else:
        x=Fraction(n*150,150+y) if i in (0,7) else Fraction(min(n,150) if i in (1,3) else max(0,n-y))
        m=x.denominator
        one=int(x*m)
        two=n*m-one
        r,s=(150*m,y*m) if a==1 else (150*m-one,y*m-two)
        expected=f'{m} {tag(cash[i],n%151)} {one} {two} {r} {s}'
        ok+=1
        fine+=m>1
    got=next(rows)
    assert got==expected,(a,i,n,got,expected)
counts=dict(all=0,some=0,never=0)
for c,back,t in product(cash,[False,True],range(4)):
    hits=[]
    for k,seen in product(range(151),[False,True]):
        answer=(150,140) if back else (6,140) if seen else (Fraction(2190,29),Fraction(2044,29))
        target=[(Fraction(2190,29),Fraction(2044,29)),(6,140),(150,140),(150,140)][t]
        hits.append(tag(c,k)==('P' if t==3 else 'R') and answer==target)
    expected='all' if all(hits) else 'some' if any(hits) else 'never'
    got=next(rows)
    assert got==expected,(c,back,t,got,expected)
    counts[got]+=1
assert list(rows)=='credit sanctions absent seller early zero basis history cut receipt promptness security timing conflict total direction'.split()
print('lodgescale7112',ok,fine,*counts.values(),16)
PY
