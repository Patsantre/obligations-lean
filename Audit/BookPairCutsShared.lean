import Audit.BookPairCutsOrder
namespace Obligations.Audit.BookPairCuts
open IndependentGuarantee IndependentGuarantee.Variation IndependentGuarantee.Cession
open BookRevokeCuts BookAutonomyCuts
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (r p a : Bool) (k : AssignmentClause) (u : Status)

def shared :=
  BookRevokeCuts.shared part objected intact yes seq 8 r .paper true .before .preserved ∧
  observe (dossier r p a k) = outcomes u ∧
  (u = .transferred ↔ r = false ∧ evidence p a k)

local notation "At" => BookPairCuts.shared part objected intact yes seq

theorem decision105 : state r p a k = u ↔ At r p a k u := by
  unfold shared
  rw [answer,BookPairCuts.distinguish]
  constructor
  · rintro rfl
    refine ⟨(BookRevokeCuts.decision105 ..).mp ?_,rfl,?_⟩
    · cases r <;> decide
    rw [moveExact]
    cases r <;> cases h : pass p a k <;> simp [state,h]
  exact fun h => h.2.1

theorem unique105 (h : At r p a k u) (z : Status) (g : At r p a k z) : u = z :=
  (BookPairCuts.distinguish u z).mp (h.2.1.symm.trans g.2.1)

theorem transfer105 (h : At r p a k .transferred) :
    r = false ∧ p = true ∧ proofOfMove p a k ∧
    (∃ t, (main p).atTime (instrument k) stepTime = .ok t ∧
      BookPair.recorded t = [(stepTime,0,3)]) ∧
    collect (dossier r p a k) 0 1 = paymentTo 3 ∧
    collect (dossier r p a k) 3 4 = paymentTo 3 := by
  obtain ⟨z,b⟩ := h.2.2.mp rfl
  obtain ⟨e,t⟩ := moveNecessary _ _ _ b
  exact ⟨z,e,(BookPair.complete ..).mpr b,t,congrArg (fun v : Sheet => v.1.1) h.2.1,
    congrArg (fun v : Sheet => v.2.2.2) h.2.1⟩

theorem earlier105 (h : At true p a k u) :
    u = .priorReview ∧ ask true .paper true 8 20 1 = paymentTo 0 ∧
    collect (dossier true p a k) 0 1 = blocked := by
  have e := ((BookPairCuts.decision105 ..).mpr h).symm
  change u = .priorReview at e
  subst u
  exact ⟨rfl,h.1.2.2.2,congrArg (fun v : Sheet => v.1.1) h.2.1⟩

end Obligations.Audit.BookPairCuts
