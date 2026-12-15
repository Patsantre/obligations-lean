import Audit.BookNoticeJoint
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

variable {I : Type} (other : I → Nat) (seq : I → Sequence) (same first : Bool) (f : Policy String)
local notation "Records" => listCases t delta other seq same first kind ok

theorem computed_reply (i : I) :
    fromDocument Records f i = some (assignedValue (sliceAt same first) provedIV) := by
  let b := certified Records f i
  have signed : fromDocument Records f i =
      some (assignedValue (initial b.source.p b.deal b.order b.data) b.deal) := b.signed
  have pay : b.source.p = limited := Eq.refl limited
  have deal : b.deal = provedIV := Eq.refl provedIV
  have data : b.data = reportAt same := Eq.refl (reportAt same)
  have order : b.order = fun _ => first := Eq.refl (fun _ => first)
  rw [pay,deal,data,order] at signed
  exact signed

theorem matching105 (v : I → Option (ClaimTransferConsistency.Result String)) :
    JointlyRealizable (enforce Records f v) ↔
      ∀ i, v i = some (assignedValue (sliceAt same first) provedIV) := by
  rw [document_exact]
  have h := computed_reply t kind ok delta other seq same first f
  exact ⟨fun eq i => (congrFun eq i).trans (h i),fun hit => funext fun i => (hit i).trans (h i).symm⟩

theorem end_balance_iff (i : I) :
    JointlyRealizable (enforce Records f (fun _ => some (assignedValue splitSale provedIV))) ↔
      same = true ∧ first = true := by
  rw [matching105]
  constructor
  · intro h
    have eq := congrArg (·.retainedLeft) (Option.some.inj (h i))
    cases same <;> cases first
    all_goals first
      | exact ⟨rfl,rfl⟩
      | exact False.elim ((show (200 : Nat) ≠ 400 by decide) eq)
  rintro ⟨rfl,rfl⟩ _
  rfl

end Obligations.Audit.BookFill.ChargeTests
