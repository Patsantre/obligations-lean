import Audit.BookPayersCapital
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)


instance (n k p s : Nat) : Decidable (forced n k p s) := by unfold forced;infer_instance
instance (n k p s x y : Nat) : Decidable (bounds n k p s x y) := by unfold bounds;infer_instance

def test (i : K) (x y : Nat) :=
  review ls cs && decide (bounds (pool ls cs t) (cap ls cs t i) (principal cs) (surety cs) x y)

def fixed (i : K) :=
  review ls cs && decide (forced (pool ls cs t) (cap ls cs t i) (principal cs) (surety cs))

theorem test_iff (date : singleDate cs t) (i : K) (m : i ∈ ids ls cs) (x y : Nat) :
    test ls cs t i x y = true ↔ attainable ls cs i x y := by
  rw [test,Bool.and_eq_true,decide_eq_true_iff,review_iff]
  constructor
  · rintro ⟨⟨ps,h⟩,b⟩
    exact (exact ls cs t date i m x y).mpr ⟨((legal ls cs t date ps h.1).mp h).1,b⟩
  intro h
  have hb := ((exact ls cs t date i m x y).mp h).2
  obtain ⟨ps,ok,_⟩ := h
  exact ⟨⟨ps,ok⟩,hb⟩

theorem fixed_iff (date : singleDate cs t) (i : K) (m : i ∈ ids ls cs) :
    fixed ls cs t i = true ↔ uniquePair (attainable ls cs i) := by
  have le : cap ls cs t i ≤ pool ls cs t := by
    have := apart (ids ls cs) i (nodup _) m (cap ls cs t)
    unfold pool;omega
  rw [fixed,Bool.and_eq_true,decide_eq_true_iff,review_iff,←boundary _ _ _ _ le]
  have eq (ok : namedOK ls cs) : attainable ls cs i =
      bounds (pool ls cs t) (cap ls cs t i) (principal cs) (surety cs) := by
    funext x y
    exact propext ((exact ls cs t date i m x y).trans (and_iff_right ok))
  constructor
  · rintro ⟨⟨ps,h⟩,u⟩
    rw [eq ((legal ls cs t date ps h.1).mp h).1]
    exact u
  intro u
  have keep := u
  obtain ⟨x,y,⟨ps,h,_⟩,_⟩ := u
  exact ⟨⟨ps,h⟩,by rw [←eq ((legal ls cs t date ps h.1).mp h).1];exact keep⟩

end Obligations.Audit.BookPayers
