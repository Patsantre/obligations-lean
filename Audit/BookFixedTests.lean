import Audit.BookFixedProof
namespace Obligations.Audit.BookFill.ChargeTests
open BookSanctionTests BookReadings Events Origin Identity BookChronology Consistency
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
open BookPaymentLiabilityTests (c)
open BookCashBankTests (L over snd2 award2 rates check2)
open BookCashContractTests (j)
open BookSuretyPayment
open PersonalLiquidationConsistency (Sequence)

variable (t : BookSanctions.Terms String String)
  (kind : t = pending ∨ t = tiny ∨ t = policy) (ok : BookSanctions.valid (ctx t))
local notation "Q" => ctx t
local notation "P" => snd2.suspension.get (by rfl)
variable (delta : Observed)

open Sales.Timed

namespace Versions
open Sales.Timed.Fixed

def statements (corrected : Bool) :=
  [statement 8 lotA,statement 9 (if corrected then {lotA with proceeds := 1200} else followUp false)]

def report : Bool → Bool → Sales.Summary String String
  | _,false => ⟨cappedOut,lotA,[],500⟩
  | false,true => reportAt false
  | true,true => ⟨cappedOut,{lotA with proceeds := 1200},[],0⟩

def dueAt (corrected latest : Bool) := if corrected && latest then 0 else 500
def part (corrected latest : Bool) := initial limited provedIV (fun _ => false) (report corrected latest)
def atDate (corrected latest : Bool) :=
  rowAt limited (date latest) provedIV (fun _ => false) (report corrected latest)

def archive (corrected : Bool) : Archive String :=
  ⟨⟨[limited],[atDate corrected false,atDate corrected true]⟩,[bankEntry],[Q],[(bankId bankEntry,delta.val)]⟩

def account : (corrected latest : Bool) → Collection String String (part corrected latest)
  | true,true => paidIV
  | true,false => accountMinor
  | false,true => accountMinor
  | false,false => accountMinor

theorem derive (corrected latest : Bool) :
    compute limited (statements corrected) endDate (date latest) 4 provedIV (fun _ => false) =
      some (report corrected latest,dueAt corrected latest) ∧
    ResaleOK limited (part corrected latest) provedIV (report corrected latest).first.sold.day endDate ∧
    TitleOK limited (part corrected latest) provedIV endDate enteredIV (account corrected latest) ∧
    sameDocument limited (part corrected latest) provedIV endDate enteredIV := by
  cases corrected <;> cases latest
  all_goals first
    | exact ⟨rfl,resaleMinor,registeredMinor,by rfl⟩
    | exact ⟨rfl,proved_ok,registeredIV,matching.2⟩

theorem entryAt (corrected latest : Bool) :
    Events.saleAt (archive t delta corrected).journal (debtOf limited) endDate (date latest) =
      some (atDate corrected latest) := by
  cases corrected <;> cases latest <;> rfl

def input (i : Bool) : Input String := ⟨limited,endDate,date i,4,provedIV,fun _ => false⟩

theorem scan :
    Sales.Timed.Fixed.check [false,true] (fun _ _ => true) input (statements false) = [] ∧
    Sales.Timed.Fixed.check [false,true] (fun _ _ => true) input (statements true) = [(false,true),(true,false)] ∧
    Sales.Timed.Fixed.check [false,true] (fun i j => i == j) input (statements true) = [] :=
  ⟨rfl,rfl,rfl⟩

end Versions
end Obligations.Audit.BookFill.ChargeTests
