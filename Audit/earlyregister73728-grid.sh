#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookEarlyRegisterComplete
open Obligations Obligations.Audit PerformanceTerm BookEarlyRegister
open BookRemedyRegister (exampleFile)
open BookChoiceGroups (Bill single)

def bit (n k : Nat) := n / 2^k % 2 == 1
def config (i : Nat) : Version :=
  ⟨⟨if bit i 0 then some .terms else none,if bit i 1 then some .custom else none⟩,
    ⟨bit i 2,bit i 3⟩,bit i 4,bit i 5⟩

def showRow (v : Version) (d : Nat) (s : Schedule) (e : Both) : String :=
  match s,e with
  | .determined w, some p =>
    let f := fun (b : Bool) (r : Row) =>
      let t := match r.timing with
       | .permittedEarly => "P"
       | .earlyWithoutRight => "E"
       | .withinPeriod => "W"
       | .afterDeadline => "L"
      let z := (offset w v b d).eventAsOf d
      let y := match z with
       | some a => if a.day == d && a.amount == 1500 then "1" else "?"
       | none => "0"
      s!"{t}{r.review.toNat}{(atCut w d 0 r).stillDue.toNat}{(atCut w d 20 r).stillDue.toNat}{y}"
    f false p.1 ++ f true p.2
  | .determined _, none => "?"
  | _, none => "-"
  | _, _ => "?"

def main : IO Unit := do
 for i in List.range 64 do
  for n in [1000,1500,1501] do
   for a in [Allowance.immediate,generalDemand] do
    for c in [[],[9,10,11,12]] do
     for disputed in [false,true] do
      for k in List.range 3 do
       let v := config i
       let u := if disputed then BookReceiveRegister.former else BookReceiveRegister.base
       let term : BookTermRegister.Version :=
         ⟨max n 1,by omega,⟨c⟩,a,2,if k == 0 then .undelivered else .received 5,
          if k == 1 then .immediate else generalDemand,3,false⟩
       let x : Case := (((BookReceiveRegister.sample u,BookThirdRegister.one.2),term),v)
       let y : Case := (x.1,{v with safe := !v.safe})
       let z : Case := (x.1,{v with accepted := !v.accepted})
       let ok := if n == 1500 && c.isEmpty then
         check 15 (exampleFile 6) none Bill single [] [] x [y] true (12,15) none else agree x y
       IO.println s!"{ok.toNat} {(agree x z).toNat}"
       for d in List.range 16 do
        let s := BookTermRegister.result x.1 d
        let e := result x d
        IO.println s!"{showRow v d s.1.1 e.1} {showRow v d s.2.1.1 e.2.1} {showRow v d s.2.2.1 e.2.2}"

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
total=matches=hidden=conflicts=reviews=0
for i,n,a,c,dispute,k in itertools.product(range(64),(1000,1500,1501),(0,7),([],range(9,13)),(0,1),range(3)):
 restriction,custom,left,right,accepted,safe=[bool(i&(1<<j)) for j in range(6)]
 flags=list(map(int,next(rows).split()))
 same=True
 empty=True
 def evaluate(day,t,length):
    global same,empty,conflicts,reviews
    if t is None or day<t:return '-'
    empty=False
    first=t+bool(length)
    last=t+length
    if length:
        while last in c:last+=1
    res=''
    for commercial in [left and right,left or right]:
        can=custom if commercial else not restriction
        tag=('P' if can else 'E') if day<first else ('L' if day>last else 'W')
        if tag=='E' and not accepted:same=False
        review=tag=='E' and not accepted and safe
        reviews+=review
        res+=tag+str(int(review))+str(int(day>=last and not accepted))+str(int(not accepted))+str(int(tag!='E'))
    conflicts+=res[0]!=res[5]
    return res
 for d in range(16):
    t={1000:3,1500:4,1501:None}[n]
    expected=[evaluate(d,t,a),evaluate(d,2 if dispute and n<=1500 else t,a),evaluate(d,5 if k else None,7 if k==2 else 0)]
    actual=next(rows).split()
    assert actual==expected,(i,n,a,c,dispute,k,d,actual,expected)
    total+=1
 assert flags==[same,empty],(i,n,a,c,dispute,k,flags,same,empty)
 matches+=same
 hidden+=empty
assert total==73728 and not list(rows)
print('earlyregister73728',total,matches,hidden,conflicts,reviews)
PY
