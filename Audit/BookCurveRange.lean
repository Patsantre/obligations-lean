import Audit.BookCurveBounds
namespace Obligations.Audit.BookCurve
open BookUnified BookBeneficiary BookSemantic Consistency
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def lookup (xs : List Point) (n : Nat) : Option (Nat × Nat) :=
  if n ≤ 450 then some (bounds xs n) else none

theorem lookup_exact (a : Input) (ha : model.admissible a) (n b : Nat) :
    (∃ limits, lookup a.history.rows n = some limits ∧ limits.1 ≤ b ∧ b ≤ limits.2) ↔
      n ≤ 450 ∧ ∃ x, realizes a x ∧ x.share n = b := by
  rw [all_values a ha]
  unfold lookup
  split <;> rename_i h <;> simp [h]

theorem outside (xs : List Point) (n : Nat) : lookup xs n = none ↔ 450 < n := by
  unfold lookup
  split <;> simp <;> omega

def maximum (xs : List Point) (n : Nat) := (bounds xs n).2

theorem maximum_allowed (xs : List Point) : allowed (maximum xs) := by
  intro n m
  have u := (upper_ge (anchors 450 50 xs) n (maximum xs n) (50+(n-450))).mp (Nat.le_refl _)
  rw [← Nat.sub_le_iff_le_add]
  apply (upper_ge (anchors 450 50 xs) m _ (50+(m-450))).mpr
  refine ⟨by omega,?_⟩
  intro r e
  have := u.2 r e
  omega

theorem both_extremes (a : Input) (ha : model.admissible a) :
    realizes a (allocate (lower (anchors 450 50 a.history.rows))) ∧
    realizes a (allocate (maximum a.history.rows)) := by
  refine ⟨realization a (valid _ ha.2.2),extend a _ (maximum_allowed _) ?_⟩
  intro r m
  have u := (upper_ge (anchors 450 50 a.history.rows) r.reimbursed
    (maximum a.history.rows r.reimbursed) (50+(r.reimbursed-450))).mp (Nat.le_refl _)
  have e := u.2 r m
  have l := ordered a ha r.reimbursed
  change lower (anchors 450 50 a.history.rows) r.reimbursed ≤ maximum a.history.rows r.reimbursed at l
  rw [interpolates _ (valid _ ha.2.2).2 r m] at l
  omega

theorem extrapolation (a : Input) (ha : model.admissible a) (n : Nat) (past : 450 ≤ n) :
    bounds a.history.rows n = (50,50+(n-450)) := by
  have pair := both_extremes a ha
  have l := (recover a _ pair.1).2.1
  have lo := (recover a _ pair.1).1 450 n
  have hi : lower (anchors 450 50 a.history.rows) n ≤ 50 := by
    apply (lower_le _ _ _).mpr
    intro r m
    have e := (valid _ ha.2.2).2 r m ⟨450,50⟩ (by simp [anchors])
    change r.attributable ≤ 50 + (r.reimbursed - 450) at e
    have t : r.reimbursed ≤ 450 := by
      simp only [anchors,List.mem_cons] at m
      rcases m with rfl|rfl|h
      · decide
      · decide
      · exact Nat.le_trans ((valid _ ha.2.2).1 r h) (by decide)
    omega
  have e := l ⟨450,50⟩ (by simp [anchors])
  have upperEq : maximum a.history.rows n = 50+(n-450) := by
    apply Nat.le_antisymm
    · exact ((upper_ge _ _ _ _).mp (show maximum a.history.rows n ≤
        upper (anchors 450 50 a.history.rows) n (50+(n-450)) from Nat.le_refl _)).1
    apply (upper_ge (anchors 450 50 a.history.rows) n _ _).mpr
    refine ⟨Nat.le_refl _,?_⟩
    intro r m
    have fit := (valid _ ha.2.2).2 ⟨450,50⟩ (by simp [anchors]) r m
    have t : r.reimbursed ≤ 450 := by
      simp only [anchors,List.mem_cons] at m
      rcases m with rfl|rfl|h
      · decide
      · decide
      · exact Nat.le_trans ((valid _ ha.2.2).1 r h) (by decide)
    change 50 ≤ r.attributable + (450-r.reimbursed) at fit
    omega
  simp only [allocate] at lo e
  change (lower (anchors 450 50 a.history.rows) n,maximum a.history.rows n) = _
  rw [upperEq]
  congr 1
  omega

end Obligations.Audit.BookCurve
