import Audit.BookNoticeBuild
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

def preDue (same first : Bool) := if same && first then 0 else 500
def sliceAt (same first : Bool) := initial limited provedIV (fun _ => first) (reportAt same)
def draft (same first : Bool) := rowAt limited 8 provedIV (fun _ => first) (reportAt same)

def eventFile (same first : Bool) : Archive String :=
  ⟨⟨[limited],[draft same first]⟩,[bankEntry],[Q],[(bankId bankEntry,delta.val)]⟩

def dueAccount : (same first : Bool) → Collection String String (sliceAt same first)
  | true, true => paidIV
  | true, false => accountMinor
  | false, true => accountMinor
  | false, false => accountMinor

theorem derive (same first : Bool) :
    compute limited (receipts same) endDate 8 4 provedIV (fun _ => first) =
      some (reportAt same,preDue same first) ∧
    ResaleOK limited (sliceAt same first) provedIV 5 endDate ∧
    TitleOK limited (sliceAt same first) provedIV endDate enteredIV (dueAccount same first) ∧
    sameDocument limited (sliceAt same first) provedIV endDate enteredIV := by
  cases same <;> cases first
  all_goals first
    | exact ⟨rfl,resaleMinor,registeredMinor,by rfl⟩
    | exact ⟨rfl,proved_ok,registeredIV,matching.2⟩

theorem entryAt (same first : Bool) :
    Events.saleAt (eventFile t delta same first).journal (debtOf limited) endDate 8 =
      some (draft same first) := by
  cases same <;> cases first <;> rfl

theorem wrong_order_rejected :
    Events.saleAt (eventFile t delta true false).journal (debtOf limited) endDate 8 ≠
      some (draft true true) := by
  rw [entryAt]
  intro bad
  have eq := congrArg (fun x : Events.Sale String => x.split.toSurety) (Option.some.inj bad)
  exact (show (0 : Nat) ≠ 200 by decide) eq

end Obligations.Audit.BookFill.ChargeTests
