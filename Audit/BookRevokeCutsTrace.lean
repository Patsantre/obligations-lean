import Audit.BookRevokeCutsFile
namespace Obligations.Audit.BookRevokeCuts
open IndependentGuarantee IndependentGuarantee.Variation
open BookAutonomyCuts BookPromiseCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open BookRevision
variable (p : Bool) (m : Medium) (a : Bool) (x n : Nat) (s : Slot)

def response (v : Nat) : Outcome → Except Error (Option (Obligation Nat (Transfer Nat)))
  | .preserved => .ok (obligation price v)
  | .collision => .error .collision
  | .withdrawn => .ok none

theorem claimExact :
    ask p m a x n (index s) = response (min (25-x) n) (outcome p m a s) := by
  rw [raw]
  cases outcome p m a s
  · simp only [prediction,finish,tailEq]
    rfl
  · rfl
  · rfl

def decision (p : Bool) (m : Medium) (a : Bool) :=
  ((recordOf p m a 8).stateAt ⟨13,2⟩).map fun st => st.decisions.head?.map Prod.snd

def stages (p : Bool) (m : Medium) (a : Bool) (t : Surety.Moment) :=
  ((recordOf p m a 8).stateAt t).map fun st => ((st.external t).isSome,(st.internal t t).isSome)

theorem firstExact :
    decision p m a = .ok (some (if !p then .noPower else if m == .oral then .wrongForm
      else if a then .awaitingBeneficiary else .accepted)) := by
  cases p
  · have e := BookRevoke.missing m
    cases m <;> cases a <;> exact e
  have e := BookRevoke.form .original m a
  cases m <;> cases a <;> exact e

theorem timeline :
    stages true m a ⟨13,2⟩ = .ok (m == .oral || a,true) ∧
    stages true m a ⟨14,2⟩ = .ok (m == .oral,true) ∧
    stages true m a ⟨15,2⟩ = .ok (m == .oral,m == .oral) := by
  have h := BookRevoke.ordinary m a
  cases m <;> cases a <;> exact h

theorem missingConsent {K P A : Type} [DecidableEq K]
    (f : Field K P A) (st : State K P) (t known : Surety.Moment)
    (h : (st.external t).map f.read ≠ (st.internal t known).map f.read) :
    ∃ r ∈ st.revisions, byTime r.atTime t = true ∧ affects f r.change = true ∧
      consent st t known r = false := by
  apply Classical.byContradiction
  intro bad
  apply h
  apply agreed
  intro r hr time affectsField
  cases e : consent st t known r
  · exact False.elim (bad ⟨r,hr,time,affectsField,e⟩)
  rfl

end Obligations.Audit.BookRevokeCuts
