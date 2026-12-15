import Audit.BookRevokeCutsObservation
namespace Obligations.Audit.BookRevokeCuts
open IndependentGuarantee IndependentGuarantee.Variation
open BookAutonomyCuts BookPromiseCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Base" => BookAutonomyCuts.shared part objected intact yes seq [entry 20 12] [entry 20 11]

variable (x : Nat) (p : Bool) (m : Medium) (a : Bool) (s : Slot) (o : Outcome)

def shared :=
  Base x 20 17 ∧
  decision p m a = .ok (some (if !p then .noPower else if m == .oral then .wrongForm
      else if a then .awaitingBeneficiary else .accepted)) ∧
  (p = true → m ≠ .oral → gap m a) ∧
  ask p m a x 20 (index s) = response 17 o

local notation "At" => BookRevokeCuts.shared part objected intact yes seq

theorem decision105 :
    (decide (x = 8) && decide (outcome p m a s = o)) = true ↔ At x p m a s o := by
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  have t := (BookAutonomyCuts.boundary105 part objected intact yes seq x 17).1
  constructor
  · rintro ⟨e,rfl⟩
    refine ⟨t.mpr e,firstExact p m a,fun _ => gapOf m a,?_⟩
    rw [claimExact,e]
    rfl
  rintro ⟨h,_,_,k⟩
  have e := t.mp h
  rw [claimExact,e] at k
  exact ⟨e,(distinguish _ _).mp k⟩

theorem unique105 (h : At x p m a s o) (y : Nat) (z : Outcome) (k : At y p m a s z) :
    x = y ∧ o = z := by
  simp only [← BookRevokeCuts.decision105,Bool.and_eq_true,decide_eq_true_eq] at h k
  exact ⟨h.1.trans k.1.symm,h.2.symm.trans k.2⟩

theorem timing105 (h : At x true .paper true s o) :
    (s = .before ↔ o = .preserved) ∧ (s = .same ↔ o = .collision) ∧
    (s = .after ↔ o = .withdrawn) ∧ gap .paper true := by
  have g := h.2.2.1 rfl (by decide)
  simp only [← BookRevokeCuts.decision105,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← h.2]
  cases s <;> simp [outcome,g]

end Obligations.Audit.BookRevokeCuts
