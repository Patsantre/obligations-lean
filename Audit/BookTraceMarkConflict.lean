import Audit.BookTraceMarkExample
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Compare
open Surety.Deadline

theorem starting : reconstructed form (fun _ => false) sarbash := by
  apply (from_documents ..).mpr
  intro _ _
  exact (from_documents ..).mp rebuilt_series (15,false) (15,false)

theorem well (i : Bool) : marksWellFormed (plan i) := by
  intro x hx
  simp only [plan,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl <;> exact Nat.le_add_right _ _

theorem compatible_self (i : Bool) :
    floorAt (questions i) (rangeAt i) ≤ ceilingAt (questions i) (rangeAt i) := by
  cases i
  · rw [once,concrete]
    decide
  rw [twice,← same,concrete]
  decide

theorem conflict : ¬floorAt (questions true) (rangeAt true) ≤ ceilingAt (questions false) (rangeAt false) := by
  rw [twice,once,← same,concrete]
  decide

theorem separates (m : Bool → Marking) (mode : Detail)
    (ok : ∀ i, marksWellFormed (m i))
    (req : requestList form origin (fun j => brief (form ()) (m j)) = questions)
    (result : ∀ i, assessed (form ()) (m i) (questions i) = rangeAt i) :
    markedSolution form (fun _ => false) origin m mode (fun _ => True) ↔
      evidenceKey mode (m false) ≠ evidenceKey mode (m true) := by
  rw [markedSolution,detailed_exact]
  change (_ ∧ _ ∧ _ ∧ compatibleClaims _ (requestList form origin (fun j => brief (form ()) (m j)))
    (fun j => assessed (form ()) (m j) (requestList form origin (fun j => brief (form ()) (m j)) j))) ↔ _
  rw [req,show (fun j => assessed (form ()) (m j) (questions j)) = rangeAt from funext result]
  constructor
  · rintro ⟨_,_,_,h⟩ sameKey
    exact conflict (h true false sameKey.symm same.symm)
  intro ne
  refine ⟨ok,starting,trivial,?_⟩
  intro i j e _
  cases i <;> cases j
  · exact compatible_self false
  · exact (ne e).elim
  · exact (ne e.symm).elim
  · exact compatible_self true

theorem solution_iff (mode : Detail) :
    markedSolution form (fun _ => false) origin plan mode (fun _ => True) ↔ mode ≠ .none := by
  rw [separates plan mode well rfl (fun _ => rfl)]
  cases mode
  · exact ⟨fun h => (h rfl).elim,fun h => (h rfl).elim⟩
  · exact ⟨fun _ h => by contradiction,fun _ => distinct⟩
  · refine ⟨fun _ h => by contradiction,?_⟩
    intro _ eq
    have bad := (sameDetail_exact .dated _ _).mpr eq
    contradiction

end Compare
end OriginTrace
end Obligations.Audit.BookFill.Intake
