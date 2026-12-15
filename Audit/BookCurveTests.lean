import Audit.BookCurveQuery
namespace Obligations.Audit.BookCurve
open BookUnified BookBeneficiary BookSemantic Consistency
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem joint_gap :
    together [⟨410,25⟩] [⟨415,30⟩] = true ∧
    together [⟨410,25⟩] [⟨420,25⟩] = true ∧
    together [⟨410,25⟩] [⟨415,30⟩,⟨420,25⟩] = false := by decide

theorem boundary :
    query [⟨410,25⟩] 420 = .ok (25,35) ∧
    query [⟨410,25⟩] 450 = .ok (50,50) ∧
    query [⟨410,25⟩] 451 = .error .amount ∧
    query [⟨410,25⟩,⟨409,25⟩] 420 = .error .history := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem outside_gap (a : Input) (ha : model.admissible a) (n : Nat) (past : 450 < n) :
    model.gap a (.principal n) ∧ query a.history.rows n = .error .amount := by
  constructor
  · rw [ambiguity a ha,gap,extrapolation a ha n (Nat.le_of_lt past),decide_eq_true_eq]
    dsimp
    omega
  · rw [query,if_pos ((chronology ..).mpr ha.2.2),(outside _ _).mpr past]

end Obligations.Audit.BookCurve
