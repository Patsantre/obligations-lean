import Audit.BookCarryJoint
namespace Obligations.Audit.BookFill.ChargeTests
open BookSanctionTests BookReadings Events Origin Identity BookChronology Consistency Sales.Timed
open BookCashBankTests (L over snd2 award2 rates check2)
open PersonalLiquidationConsistency (Sequence)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def makeAfter (d : Identity.Case String String sarbash) (same : Bool)
    (p : d.p = limited) (k : d.cut = endDate) (t : d.day = 8)
    (out : d.out = receive cappedOut 5 partialSale) : Record String String := by
  have eq : portionAt (Sales.Summary.pool limited (reportAt same))
      (reportAt same).lots provedIV (fun _ => false) = partialSale := early_part same
  refine ⟨d,receipts same,4,reportAt same,provedIV,enteredIV,fun _ => false,?_,?_,?_,?_⟩
  · rw [p,k,t]; exact read_receipts same
  · rw [p,out,eq]; rfl
  · rw [p,k,eq]; exact resaleMinor
  rw [p,k,eq]; rfl

variable {I : Type} (other : I → Nat) (seq : I → Sequence)
  (t : BookSanctions.Terms String String)
  (kind : t = pending ∨ t = tiny ∨ t = policy) (ok : BookSanctions.valid (ctx t))
  (delta : Observed) (f : Policy String) (same : Bool)

local notation "Cases" => archivePlan (fun _ => false) other seq t delta kind ok
local notation "Sources" => applyPolicy (Sales.trials Cases) f

theorem groupedPartial : Sales.Summary.grouped limited (statementAt false) = receive cappedOut 5 partialSale := rfl

theorem atIndex (i : I) (which : I → Bool) :
    (archivePlan which other seq t delta kind ok i).summary = statementAt (which i) := rfl

theorem oldOutput (i : I) : (books Sources i).out = Sales.Summary.grouped limited (statementAt false) :=
  by
    have pay : (Sales.bookAt Cases f i).p = limited := Eq.refl limited
    have data : ((Cases) i).summary = statementAt false :=
      atIndex other seq t kind ok delta i (fun _ => false)
    have h := (Sales.originAt Cases f i).2.1
    rw [pay,data] at h
    exact h

noncomputable def revisedCase (i : I) : Record String String :=
  makeAfter (books Sources i) same (Eq.refl limited) (Eq.refl endDate) (Eq.refl 8)
    ((oldOutput other seq t kind ok delta f i).trans groupedPartial)

theorem revised105 :
    Sales.Timed.joint (revisedCase other seq t kind ok delta f same) (ties Sources) :=
  choices105 (Sales.trials Cases) f (revisedCase other seq t kind ok delta f same)
    (Eq.refl (books Sources)) (fun _ _ _ => Eq.refl (receipts same))

end Obligations.Audit.BookFill.ChargeTests
