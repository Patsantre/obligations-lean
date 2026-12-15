import Audit.BookTraceAllAmounts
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


open Identity
variable {J : Type _} (requests : J → Request) (target : J → Nat)

def fitsTargets :=
  (∀ j, minimum (requests j) ≤ target j ∧ target j ≤ maximum (requests j)) ∧
  ∀ i j, requests i = requests j → target i = target j

theorem extend_targets (h : fitsTargets requests target) :
    ∃ choice : Selection, ∀ i, award choice (requests i) = target i := by
  let hit := fun u => ∃ j, requests j = u
  letI : ∀ u, Decidable (hit u) := fun _ => Classical.propDecidable _
  let pick : Selection := fun u => if e : hit u then target e.choose else minimum u
  refine ⟨pick,?_⟩
  intro i
  have found : hit (requests i) := ⟨i,rfl⟩
  have eq : pick (requests i) = target i := (dif_pos found).trans (h.2 _ i found.choose_spec)
  rw [award,eq,Nat.max_eq_right (h.1 i).1,Nat.min_eq_right (h.1 i).2]

theorem decision_inj {x y : Nat} (e : decisionOf x = decisionOf y) : x = y := by
  unfold decisionOf at e
  injection e with _ s
  injection s with _ v
  exact Option.some.inj v

theorem required {u : Request} {n : Nat} {g : Question → Reply}
    (valid : SuretyConsistency.filingModel.admissible u)
    (ok : sound g) (eq : g (issue u) = decisionOf n) :
    minimum u ≤ n ∧ n ≤ maximum u := by
  obtain ⟨x,w,give⟩ := ok (issue u) valid
  have e : n = x := decision_inj (eq.symm.trans give)
  subst n
  exact w.1

theorem must_fit (valid : ∀ i, SuretyConsistency.filingModel.admissible (requests i))
    {g : Question → Reply} (ok : sound g)
    (give : ∀ i, g (issue (requests i)) = decisionOf (target i)) :
    fitsTargets requests target := by
  refine ⟨fun i => required (valid i) ok (give i),?_⟩
  intro i j eq
  apply decision_inj
  rw [← give,← give,eq]

theorem changed_issue (u : Request) (choice : Selection) (f : Question → Reply) :
    changeLaw choice f (issue u) = decisionOf (award choice u) := by
  unfold changeLaw
  rw [dif_pos (show (issue u).q = paragraph .suit from rfl)]
  rfl

end OriginTrace
end Obligations.Audit.BookFill.Intake
