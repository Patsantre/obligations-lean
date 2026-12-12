import Audit.RecourseCreditOutcomes

namespace Obligations.Audit.RecourseCoveredOrders
open Consistency PluralObligation Recourse RecourseAllocation RecourseAllocation.Reimbursement
open SolidaryPaymentHistory RecourseTiedCredits RecourseCreditOutcomes

/-- Отбор порядков по реконструкции распределения. Возмещения, выходящие
за пределы возможной таблицы на дату среза, исключают этот порядок. -/
def coveredPosition (shares : Division 2 face) (paid : Payments 2 2) (b : External 2 face) :
    Option (Nat × Nat × Nat) :=
  if (∀ i, receivedBy paid i ≤ initialExcess b shares i) ∧
     (∀ j, paidBy paid j ≤ shares.amount j - b.attributed j) then
    some (position shares (receivedBy paid) b)
  else none

def allocationFile (h : SolidaryPaymentHistory.History P 2 face) (cut known : Surety.Moment)
    (rows : List (Receipt 2)) : Assessment (RecourseAllocation.File 2) Unit :=
  ⟨⟨outside (appendAt h cut rows),h.shares⟩,cut,known,()⟩

theorem covered_orders_exact (h : SolidaryPaymentHistory.History P 2 face) (cut known : Surety.Moment)
    (clock : known.before cut = false) (grounds : PluralConsistency.applicable h.grounds)
    (refunds : List (Transfer 2 2)) (x y : List (Receipt 2)) (v : Nat × Nat × Nat) :
    let paid := atCut refunds cut
    some v ∈ outcomes (coveredPosition h.shares paid) (PluralConsistency.ledger (outside h) cut) x y ↔
      ∃ z, Merge x y z ∧
        (∃ t, Composition.Witness (RecourseAllocation.model 2) (allocationFile h cut known z) t ∧
          ∀ i j, paid i j ≤ t.amount i j) ∧
        ∃ o, Composition.Witness (PartialRecourse.model P) (laterFile h cut known (receivedBy paid) z) o ∧
          (o.1.balance,o.2.due 0,o.2.due 1) = v := by
  intro paid
  rw [outcomes_exact]
  let b := PluralConsistency.ledger (outside h) cut
  have supported (z : List (Receipt 2)) := witness_at_cut_iff (allocationFile h cut known z) refunds
  have convert (z : List (Receipt 2)) : (∃ t, Composition.Witness (RecourseAllocation.model 2)
      (allocationFile h cut known z) t ∧ ∀ i j, paid i j ≤ t.amount i j) ↔
      Fits paid (initialExcess (applyRows b z) h.shares) (fun j => h.shares.amount j - (applyRows b z).attributed j) := by
    simpa only [allocationFile,book_append,b,paid] using supported z
  constructor
  · rintro ⟨z,mix,eq⟩
    unfold coveredPosition at eq
    split at eq
    next fits =>
      obtain ⟨o,w⟩ := PartialRecourse.partial_recourse_joint (laterFile h cut known (receivedBy paid) z)
        ((PartialRecourse.same_admissible ..).mpr ⟨clock,grounds⟩)
      exact ⟨z,mix,(convert z).mpr fits,o,w,(position_of_witness h cut known (receivedBy paid) z o w).trans (Option.some.inj eq)⟩
    next => contradiction
  · rintro ⟨z,mix,support,o,w,eq⟩
    have fits := (convert z).mp support
    unfold Fits at fits
    dsimp only [b] at fits
    exact ⟨z,mix,by rw [coveredPosition,if_pos fits,
      ← position_of_witness h cut known (receivedBy paid) z o w,eq]⟩

private def opening : External 2 100 := (Account.start _).post 0 70
private def reports (amount : Nat) :=
  let paid := atCut [⟨0,1,amount,⟨1,0⟩⟩] ⟨1,0⟩
  outcomes (coveredPosition (Division.equal 2 50) paid) opening [(0,10),(0,20)] [(1,15)]

example : reports 35 = [some (0,15,0),some (0,0,0)] ∧
    reports 40 = [some (0,10,0),none] ∧ reports 51 = [none] := by decide

end Obligations.Audit.RecourseCoveredOrders
