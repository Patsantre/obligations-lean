import Audit.BookRevokeCutsTrace
namespace Obligations.Audit.BookRevokeCuts
open IndependentGuarantee IndependentGuarantee.Variation
open BookAutonomyCuts BookPromiseCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open BookRevision
variable (m : Medium) (a : Bool)

def gap :=
  ∃ st, (recordOf true m a 8).stateAt ⟨14,2⟩ = .ok st ∧
    ∃ r ∈ st.revisions, byTime r.atTime ⟨14,2⟩ = true ∧
      affects (amount (P := Nat)) r.change = true ∧ consent st ⟨14,2⟩ ⟨14,2⟩ r = false

theorem gapOf (written : m ≠ .oral) : gap m a := by
  have e := (timeline m a).2.1
  unfold stages at e
  cases h : (recordOf true m a 8).stateAt ⟨14,2⟩ with
  | error _ => rw [h] at e; contradiction
  | ok st =>
    refine ⟨st,h,missingConsent amount st ⟨14,2⟩ ⟨14,2⟩ ?_⟩
    rw [h] at e
    have f : (m == .oral) = false := by simp [written]
    rw [f] at e
    cases x : st.external ⟨14,2⟩ <;> cases y : st.internal ⟨14,2⟩ ⟨14,2⟩ <;>
      simp [x,y,Except.map] at e ⊢

theorem distinguish (o z : Outcome) : response 17 o = response 17 z ↔ o = z := by
  cases o <;> cases z <;> simp [response,obligation,Money.paymentDuty]

end Obligations.Audit.BookRevokeCuts
