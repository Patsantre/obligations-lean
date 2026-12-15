import Audit.BookVersionsArchive
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Events CourtAwardRange

private theorem leastUpperEndpoint (p : Nat → Prop) (n : Nat) (ok : p n) :
    ∃ m, p m ∧ ∀ k, p k → m ≤ k := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    by_cases h : ∃ k, k < n ∧ p k
    · obtain ⟨k,lt,hk⟩ := h
      exact ih k lt hk
    exact ⟨n,ok,fun k hk => Nat.le_of_not_lt (fun lt => h ⟨k,lt,hk⟩)⟩

theorem interval_intersection (b : I → Awards)
    (pairwise : ∀ i j, ∃ x, (b i).admits x ∧ (b j).admits x) :
    ∃ x, ∀ i, (b i).admits x := by
  let upper := fun u => ∃ i l, b i = .interval l u
  by_cases has : ∃ u, upper u
  · obtain ⟨u,h⟩ := has
    obtain ⟨m,⟨j,l,e⟩,minimal⟩ := leastUpperEndpoint upper u h
    refine ⟨some m,fun i => ?_⟩
    obtain ⟨x,a,c⟩ := pairwise i j
    rw [e] at c
    cases x with
    | none => contradiction
    | some n =>
      cases f : b i with
      | openMinimum => rw [f] at a; contradiction
      | interval p q =>
        rw [f] at a
        exact ⟨Nat.le_trans a.1 c.2,minimal q ⟨i,p,f⟩⟩
  refine ⟨none,fun i => ?_⟩
  cases e : b i with
  | openMinimum => trivial
  | interval p q => exact False.elim (has ⟨q,i,p,e⟩)

end Obligations.Audit.BookFill.Versions
