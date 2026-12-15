#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookFXRegisterComplete
open Obligations Obligations.Audit BookFXRegister CurrencyClause
open BookRemedyRegister (exampleFile)
open BookChoiceGroups (Bill single)

def evidence (j : Nat) : Evidence :=
  ⟨fun _ d =>
    let k := if d < 3 then baseRate else nextRate
    match j with
    | 0 => .missing
    | 1 => .centralBank baseRate
    | 2 => .centralBank k
    | 3 => .unquotedWithCross k ⟨3,2,by decide,by decide⟩
    | 4 => .centralBank nextRate
    | 5 => if d < 3 then .centralBank baseRate else .missing
    | 6 => .centralBank ⟨1,4,by decide,by decide⟩
    | _ => .centralBank (if d < 3 then baseRate else ⟨14,6,by decide,by decide⟩),
   fun src _ d =>
    if j == 1 || j == 2 || j == 6 then
      .proven (if src == .byLaw || d < 3 then .one else baseRate)
    else if j == 3 || j == 4 then .courtFoundInsufficient else .undetermined⟩

def setup (k j src round n path width : Nat) : Version :=
  let v : Valuation := ⟨if src == 0 then .official else if src == 1 then .byLaw else .byAgreement,
    if width == 5 then (fun _ => 2) else id,if round == 0 then .exact else .agreedHalfUp⟩
  let clause := match k with
    | 0 => Clause.rubles
    | 1 => .foreignPayment "U" .permittedByLaw v
    | 2 => .foreignPayment "U" .undetermined v
    | 3 => .foreignPayment "U" .contractDoesNotSurvive v
    | 4 => .foreignPayment "U" .invalidButContractSurvivesUnperformed v
    | 5 => .foreignDebtPaymentUnspecified "U" v
    | _ => .equivalent (.foreignCurrency "U") v
  let w : BankPayment.Wire Nat Nat :=
    ⟨if path < 2 then 2 else 1,1,if path == 5 then 2 else 1,
      if path == 0 then some 3 else none,if path == 3 then none else some 4⟩
  {make ⟨clause,n,evidence j⟩ with
    transfer := w
    sent := if path == 4 then BookSiteRegister.first else BookSiteRegister.second,
    window := ⟨2,2+width,Nat.le_add_right _ _⟩}

def showQ : Quote → String
  | .noClaim => "Z"
  | .gap => "G"
  | .pay .rubles n _ => s!"R{n}"
  | .pay (.foreignCurrency "U") n _ => s!"U{n}"
  | .issue .foreignClauseUndetermined => "F"
  | .issue .contractCannotBeAssumed => "C"
  | .issue .rateEvidenceMissing => "M"
  | .issue .paymentRoundingNeeded => "P"
  | _ => "!"
def showR : Report → String
  | .wrongDestination => "X"
  | .notCredited => "N"
  | .dated d q => s!"{d}:{showQ q}"
  | .openDate c => "D:" ++ String.intercalate "," (c.values.map showQ) ++ "/" ++ c.common.elim "-" showQ

def main : IO Unit := do
 for k in List.range 7 do
  for j in List.range 8 do
   for src in List.range 3 do
    for rounding in List.range 2 do
     for n in [0,1,2,3,9,900,2100,4200,999999] do
      for path in List.range 6 do
       for width in List.range 6 do
        let v := setup k j src rounding n path width
        let a := result v
        let b := setup k j src rounding n path 5
        let ok := if n == 900 && width == 2 && src == 0 then
          check 15 (exampleFile 6) none Bill single [] [] (sample v) [sample b] true (12,15) none
          else decide (a = result b)
        IO.println s!"{showR a.1} {showR a.2} {ok.toNat}"

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
from fractions import Fraction
rows=iter(open(sys.argv[1]))
count=conflicts=changes=common=0
base=Fraction(7,3)
for k,j,src,rnd,n,path,width in itertools.product(range(7),range(8),range(3),range(2),[0,1,2,3,9,900,2100,4200,999999],range(6),range(6)):
 def price(later,d):
    if not n:return 'Z'
    if k==0:return 'R'+str(n)
    if k==1:return 'U'+str(n)
    if k==2:return 'F'
    if k==3:return 'C'
    if not later and k in (4,5):return 'G'
    value=base if d<3 else base*2
    if src and j in (1,2,6):
        rate=Fraction(1) if src==1 or d<3 else base
    elif src and not (later and j in (3,4)):return 'M'
    else:
        rate=[None,base,value,value*Fraction(3,2) if later else None,base*2,base if d<3 else None,Fraction(1,4),base][j]
    if rate is None:return 'M'
    due=n*rate
    if not rnd and due.denominator!=1:return 'P'
    total=int(due+Fraction(1,2))
    return 'R'+str(total) if total else 'Z'
 def evaluate(w):
    def quote(later,d):return price(later,2 if w==5 else d)
    if path>=4:return ['X','X']
    if path==1:return ['N','N']
    if path==0:return ['3:'+quote(l,3) for l in (False,True)]
    vals=[quote(False,d) for d in range(2,3+w)]
    fixed=vals[0] if len(set(vals))==1 else '-'
    return ['D:'+','.join(vals)+'/'+fixed,'N' if path==3 else '4:'+quote(True,4)]
 pair=evaluate(width)
 actual=next(rows).split()
 expected=pair+[str(int(pair==evaluate(5)))]
 assert actual==expected,(k,j,src,rnd,n,path,width,actual,expected)
 changes+=pair[0].endswith('/-')
 common+=pair[0].startswith('D:') and not pair[0].endswith('/-')
 conflicts+=pair[0]!=pair[1]
 count+=1
assert count==108864 and not list(rows)
print('fxregister108864',count,conflicts,changes,common)
PY
