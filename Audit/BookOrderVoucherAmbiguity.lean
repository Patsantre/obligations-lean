import Audit.BookOrderVoucherPossible
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
open Subsidiary (Portion)

open PortionPartitionConsistency
namespace Distribution

open ChargeTests BookSanctionTests
variable (delta : Observed)

def answers := amounts (solutions (fun _ => 1000) (standard.map Voucher.ref) (checkAll delta))
  OrderAudit.raw.debt ⟨5,2⟩ ⟨200,300⟩

theorem in_answers (xs : List (Voucher String)) (same : xs.map Voucher.ref = standard.map Voucher.ref)
    (yes : checkAll delta xs = some true) :
    amountAt OrderAudit.raw.debt ⟨5,2⟩ ⟨200,300⟩ xs ∈ answers delta := by
  let f : Policy String := fun _ => none
  have filedOk := sample_filed delta true true f
  have cover : ∀ i : Unit, i ∈ [()] := by intro i; cases i; simp
  have proof := (verify105 _ _ one [()] (fun _ => enteredIV)
    (fun _ => Rival.proofAt 150) (fun _ => Rival.report 150) (fun _ => continued)
    (fun _ => "доля 600") (fun _ => 200) (also ⟨5,3⟩) (fun _ => 1000) flag xs
    filedOk cover (by intro i; cases i; rfl) (Rival.aligned_example delta f)).mp yes
  exact (possible105 _ _ one [()] (fun _ => enteredIV)
    (fun _ => Rival.proofAt 150) (fun _ => Rival.report 150) (fun _ => continued)
    (fun _ => "доля 600") (fun _ => 200) (also ⟨5,3⟩) (fun _ => 1000) flag
    filedOk cover (by intro i; cases i; rfl) (Rival.aligned_example delta f)
    (standard.map Voucher.ref) OrderAudit.raw.debt ⟨5,2⟩ ⟨200,300⟩ _).mpr
      ⟨xs,same,proof.1,proof.2,rfl⟩

theorem ambiguous : 0 ∈ answers delta ∧ 100 ∈ answers delta := by
  have a := in_answers delta alternate rfl (alternate_ok delta)
  have b := in_answers delta standard rfl (swap_counterexample delta).2.1
  unfold amountAt at a b
  rw [different_parts.2.2.2.2] at a
  rw [different_parts.2.2.2.1] at b
  exact ⟨a,b⟩

end Distribution
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
