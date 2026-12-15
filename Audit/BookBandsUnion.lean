import Audit.BookBandsCount
namespace Obligations.Audit.BookBands
open Surety.Deadline

theorem sweep_exact (past cursor : Nat) (xs : List Band) (h : sorted xs) :
    sweep past cursor xs = count (fun i => cursor ≤ i ∧ hit xs i) past := by
  induction xs generalizing cursor with
  | nil => simp [sweep_nil,hit,empty_count]
  | cons b xs ih =>
    rw [sorted] at h
    let stop := min past b.past
    let first := max cursor b.first
    let next := max cursor stop
    have splitAt (i : Nat) (lt : i < past) :
        (cursor ≤ i ∧ hit (b::xs) i) ↔ (first ≤ i ∧ i < stop) ∨ (next ≤ i ∧ hit xs i) := by
      rw [hit_cons]
      unfold inside
      dsimp only [next,stop,first]
      constructor
      · rintro ⟨le,here|tail⟩
        · left; omega
        by_cases t : i < b.past
        · obtain ⟨x,mem,a,_⟩ := tail
          have := h.1 x mem
          left; omega
        exact Or.inr ⟨by omega,tail⟩
      rintro (inB|⟨le,tail⟩)
      · exact ⟨by omega,Or.inl (by omega)⟩
      exact ⟨by omega,Or.inr tail⟩
    have separate (i : Nat) (_ : i < past) (l : first ≤ i ∧ i < stop) :
        ¬(next ≤ i ∧ hit xs i) := by
      dsimp only [next]
      omega
    rw [sweep_cons,ih _ h.2,congr_count past splitAt,disjoint_count past separate,interval_count]
    dsimp only [next,first,stop]
    rw [← Nat.min_assoc, Nat.min_self]

theorem covered_exact (u : Band) (xs : List Band) :
    coveredUnits u xs = count (fun i => inside u i ∧ hit xs i) u.past := by
  have h := ordered_spec xs
  rw [implementation,sweep_exact _ _ _ h.1]
  apply congr_count
  intro i lt
  simp only [inside,hit,h.2,lt,and_true]

theorem coverage_mono (u : Band) {xs ys : List Band}
    (h : ∀ i, inside u i → hit xs i → hit ys i) :
    coveredUnits u xs ≤ coveredUnits u ys := by
  rw [covered_exact,covered_exact]
  exact mono_count _ (fun i _ e => ⟨e.1,h i e.1 e.2⟩)

theorem coverage_eq (u : Band) {xs ys : List Band}
    (h : ∀ i, inside u i → (hit xs i ↔ hit ys i)) :
    coveredUnits u xs = coveredUnits u ys :=
  Nat.le_antisymm (coverage_mono u fun i m => (h i m).mp) (coverage_mono u fun i m => (h i m).mpr)

theorem same_members (u : Band) {xs ys : List Band} (h : ∀ b, b ∈ xs ↔ b ∈ ys) :
    coveredUnits u xs = coveredUnits u ys := by
  apply coverage_eq
  intro i _
  simp only [hit,h]

end Obligations.Audit.BookBands
