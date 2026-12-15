#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSiteRegisterComplete
open Obligations Obligations.Audit BookSiteRegister BookSite PlaceOfPerformance
open BookRemedyRegister (exampleFile)
open BookChoiceGroups (Bill single)

def proofAt (i k : Nat) : Option Nat :=
  match (i / (3^k))%3 with
  | 0 => none
  | 1 => some 1
  | _ => some 2

def evidence (i : Nat) : Evidence Nat
  | .law => proofAt i 0
  | .otherLegalAct => proofAt i 1
  | .contract => proofAt i 2
  | .custom => proofAt i 3
  | .natureOfDuty => proofAt i 4

def scenario (k i j : Nat) : Version :=
  let kind : Kind Nat := match k with
    | 0 => .immovable 1
    | 1 => .withCarriage 2
    | 2 => .businessGoods 1 true
    | 3 => .businessGoods 1 false
    | 4 => .cash
    | 5 => .wire 1
    | _ => .other
  let ms := match j with
    | 0 => []
    | 1 => [move 4 11 .creditor,back]
    | 2 => [move 6 11 .creditor,back]
    | _ => [move 4 0 .debtor]
  ⟨3,4,kind,evidence i,ms⟩

def showV : Verdict → String
  | none => "-"
  | some (t,y) =>
    let s := match t with
      | .earlyWithoutRight => "E"
      | .withinPeriod => "W"
      | .afterDeadline => "L"
      | .permittedEarly => "P"
    s ++ y.elim "?" fun b => toString b.toNat

def bit (n k : Nat) := n / 2^k % 2 == 1
def who (i j : Nat) : PerformanceCosts.Role := if bit i j then .creditor else .debtor
def fee (i j : Nat) := if bit i (j+3) then 5+j else 0
def path (i t : Nat) : List (Move Endpoint) :=
  [⟨first,⟨second,by decide,(bit i 6).toNat,who i 0⟩,none,fee i 0⟩,
   ⟨second,⟨third,by decide,t,who i 1⟩,some 3,fee i 1⟩,
   ⟨third,⟨first,by decide,5+(bit i 7).toNat,who i 2⟩,none,fee i 2⟩]

def code : Option (Option (Option Nat)) → String
 | none => "X"
 | some none => "?"
 | some (some none) => "-"
 | some (some (some d)) => toString d

def main : IO Unit := do
 for k in List.range 7 do
  for i in List.range 243 do
   for j in List.range 4 do
    let v := scenario k i j
    let x := sample v
    let y := sample {v with moves := renotify (fun _ => some 0) v.moves}
    let ok := if i % 27 == 0 then check 15 (exampleFile 6) none Bill single [] [] x [y] true (12,15) none
      else fits v && fits y.2 && decide (trace v = trace y.2)
    IO.println s!"{(consistent v).toNat} {ok.toNat} {(decide (trace v = trace {bare with moves := [move 4 11 .creditor,back]})).toNat}"
    for d in List.range 8 do
      if fits v then
        let r := (record v).2 d
        let risk := match r.risk with
          | none => "-"
          | some .debtor => "D"
          | some .creditor => "C"
        IO.println s!"{r.place} {r.debtor} {r.creditor} {risk} {showV (result x d .strict true 1)} {showV (result x d .broad true 2)}"

 for i in List.range 256 do
  for t in [2,3,4] do
   let ms := path i t
   for d in List.range 8 do
    let site := location 1 d (offices ms)
    let bill := fun r => s!"{charge r d ms} {charge r d (offices ms)} {charge r d (retained ms)}"
    for sent in [first,second,third] do
     for same in [false,true] do
      let w : BankPayment.Wire Nat Nat := ⟨if same then sent.bank else 3,sent.bank,sent.office,some 6,some 7⟩
      let read := fun r => code (routed first ms d sent w r)
      IO.println s!"{site} {bill .debtor} {bill .creditor} {read .sarbash} {read .plenum54}"

 let versions := (List.range 256).map fun i => {bare with moves := offices (path i 3)}
 for x in versions do
  for y in versions do
   let eq := decide (trace x = trace y)
   let same := (List.range 8).all fun d => decide ((record x).2 d = (record y).2 d)
   IO.println s!"{eq.toNat} {same.toNat}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
valid=periods=banks=gaps=0
for k,i,j in itertools.product(range(7),range(243),range(4)):
    special={i//(3**b)%3 for b in range(5)}-{0}
    origin=next((i//(3**b)%3 for b in range(5) if i//(3**b)%3),[1,2,1,3,4,1,3][k])
    ok=len(special)<2 and (j==0 or (origin==1 and j!=2))
    flags=list(map(int,next(rows).split()))
    assert flags==[len(special)<2,ok,j==1 and origin==1],(k,i,j,flags)
    valid+=ok
    if not ok:continue
    for d in range(8):
        periods+=1
        actual=next(rows).split()
        place=origin
        debtor=creditor=0
        risk='-'
        if j and d>=4:
            place=2
            creditor=11 if j==1 else 0
            if d==4:risk='C' if j==1 else 'D'
            if j==1 and d>=6:
                place=1
                debtor=11
                if d==6:risk='D'
        def verdict(start,site):
            if d<start:return '-'
            tag='E' if d==start else 'W'
            return tag+(str(int(d==start)) if site==place else '?')
        expected=list(map(str,[place,debtor,creditor,risk,verdict(4,1),verdict(2,2)]))
        assert actual==expected,(k,i,j,d,actual,expected)
for i,t,d in itertools.product(range(256),[2,3,4],range(8)):
    current=0
    fees=[0]*6
    for j,day in enumerate([(i>>6)&1,t,5+(i>>7)]):
        if d<day:break
        current=(j+1)%3
        base=3*((i>>j)&1)
        fee=(5+j)*((i>>(3+j))&1)
        fees[base]+=fee
        fees[base+(1 if j else 2)]+=fee
    for sent,same in itertools.product(range(3),[False,True]):
        verdict=['X','X'] if sent!=current else (['?','7'] if same else ['6','6'])
        expected=list(map(str,[[1,1,2][current]]+fees))+verdict
        actual=next(rows).split()
        assert actual==expected,(i,t,d,sent,same,actual,expected)
        banks+=1
        gaps+=verdict[0]!=verdict[1]
def calendar(i):
    place=1
    running=[0,0]
    result=[]
    for day in range(8):
        risk=None
        if day==3 or day==5+(i>>7):
            j=1 if day==3 else 2
            place=2 if j==1 else 1
            risk=(i>>j)&1
            running[risk]+=(5+j)*((i>>(j+3))&1)
        result.append((place,*running,risk))
    return result
history=[calendar(i) for i in range(256)]
pairs=equal=0
for a,b in itertools.product(history,repeat=2):
    actual=list(map(int,next(rows).split()))
    assert actual==[a==b,a==b],(a,b,actual)
    equal+=a==b
    pairs+=1
assert periods==7048 and valid==881 and banks==36864 and pairs==65536 and not list(rows)
print('siteregister116252',6804,periods,valid,banks,gaps,pairs,equal)
PY
