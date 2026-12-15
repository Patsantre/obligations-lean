#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookYieldRegisterComplete
open Obligations Obligations.Audit BookYieldRegister InterestForUse
open BookRemedyRegister (exampleFile)
open BookChoiceGroups (Bill single)

def bit (n i : Nat) := n / (2^i) % 2 == 1
def cal (j d : Nat) : Day :=
  let a := if d == 1 then some 35000 else some 365000
  let y := if j == 4 && d == 2 then Year.leap else .common
  match j with
  | 1 => ⟨y,if d == 2 then none else a,some 730000,none⟩
  | 2 => ⟨y,a,none,if d == 3 then some 0 else none⟩
  | 3 => ⟨y,none,none,some (if d == 2 then 0 else 35000)⟩
  | _ => ⟨y,a,some 730000,none⟩

def capAt : Nat → Capitalization
  | 0 => .noClause
  | 1 => .stipulated .ordinary 9
  | 2 => .stipulated .bankDeposit 0
  | 3 => .stipulated .businessOfBoth 9
  | 4 => .stipulated .bankDeposit 10
  | _ => .stipulated .businessOfBoth 11

def showRow : Row → String
 | none => "-"
 | some (m,b,p) =>
   let c := match m with
     | .rubles => "R"
     | .foreignCurrency code => code
   let z := match p with
     | .failed .rateMissing => "M"
     | .failed .roundingNeeded => "Q"
     | .failed .periodReversed => "T"
     | .failed .insufficientAccruedInterest => "B"
     | .booked k a e => s!"{k},{a.costs},{a.useInterest},{a.principal},{a.delayInterest},{e}"
   s!"{c}{b.toNat}:{z}"

def large := BookFXRegister.sample (BookFXRegister.make
  ⟨.foreignPayment "USD" .permittedByLaw {},2100,BookFXRegister.rates BookFXRegister.nextRate⟩)

def main : IO Unit := do
 for i in List.range 8 do
  for k in List.range 6 do
   for half in [false,true] do
    for j in List.range 5 do
     for start in [0,1,2,4] do
      for paid in [0,20,5000] do
       let v : Version := ⟨bit i 0,bit i 1,if bit i 2 then some .agreement else none,start,cal j,
         capAt k,if half then .agreedHalfUp else .exact,10,2,3,paid⟩
       for fx in [BookFXRegister.changing,BookFXRegister.one,BookFXRegister.foreign,
           BookFXRegister.unsaid,BookFXRegister.old,BookFXRegister.otherBank BookFXRegister.changing.2,large] do
        let x : Case := (fx,v)
        let y : Case := (fx,{v with cap := .noClause})
        let test := if paid == 20 && start == 1 && j == 1 && half then
          check 15 (exampleFile 6) none Bill single [] [] x [y] true (12,15) none
          else agree x y
        IO.println s!"{(reference v).toNat} {test.toNat}"
        for newer in [false,true] do
         for later in [false,true] do
          for d in [2,3] do
           IO.println (showRow (result x newer later d))

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
from fractions import Fraction
rows=iter(open(sys.argv[1]))
count=errors=lift=matches=visible=0
for i,k,half,j,start,paid,fx in itertools.product(range(8),range(6),range(2),range(5),(0,1,2,4),(0,20,5000),range(7)):
 flags=list(map(int,next(rows).split()))
 old=(i&3)==1
 def post(cap,newer,later,d):
    if fx==4 or ((newer or fx==5) and d!=3) or (fx==3 and not newer):return '-'
    n=2100 if fx==6 else (21 if d==2 or fx in (1,2) else 42)
    active=bool(i&4) if later else old
    enabled=active and d>start
    b=[0,0,0,9,10,11][cap] if enabled else 0
    prefix=('USD' if fx in (2,6) else 'R')+str(int(0<b<=10))+':'
    if d<start:return prefix+'T'
    if b>10:return prefix+'B'
    exact=Fraction()
    if enabled:
        for day in range(start+1,d+1):
            year=366 if j==4 and day==2 else 365
            if j==3:rate=0 if day==2 else 35000
            elif j==2 and day==3:rate=0
            elif later:
                if j==2:return prefix+'M'
                rate=730000
            else:
                if j==1 and day==2:return prefix+'M'
                rate=35000 if day==1 else 365000
            exact+=Fraction((n+b)*rate,10000*year)
    if not half and exact.denominator!=1:return prefix+'Q'
    fee=int(exact+Fraction(1,2))
    extra=paid
    left=[]
    for amount in [2,10+fee,n,3]:
        left.append(max(amount-extra,0))
        extra=max(extra-amount,0)
    assert sum(left)+paid==15+fee+n+extra
    return prefix+','.join(map(str,[fee,*left,extra]))
 same=True
 for newer,later,d in itertools.product(range(2),range(2),(2,3)):
    expected=post(k,newer,later,d)
    actual=next(rows).strip()
    assert actual==expected,(i,k,half,j,start,paid,fx,newer,later,d,actual,expected)
    same &= expected==post(0,newer,later,d)
    count+=1
    visible+=expected!='-'
    errors+=expected.endswith(tuple('MQTB'))
    lift+='1:' in expected
 assert flags==[old,same],(i,k,half,j,start,paid,fx,flags,old,same)
 matches+=same
assert count==322560 and not list(rows)
print('yieldregister322560',count,visible,errors,lift,matches)
PY
