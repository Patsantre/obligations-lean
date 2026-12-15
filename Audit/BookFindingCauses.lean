import Audit.BookFindingExample
namespace Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open IndependentGuarantee.Variation
open IndependentGuarantee.Presentation (Filing)
variable {Key Party : Type} [DecidableEq Key] [DecidableEq Party]

open Lean in
elab "claimImpl%" id:ident : term => do
  let n := Name.num `_private.Obligations.BeneficiaryLiability 0 ++
    `Obligations.IndependentGuarantee.BeneficiaryLiability ++ id.getId
  return mkConst n (if id.getId == `distinctRows then [Level.zero] else [])

abbrev conduct := claimImpl% conductAt
abbrev exposure := claimImpl% exposureAt
abbrev netOf := claimImpl% net
abbrev distinct := claimImpl% distinctRows

abbrev Causes := List (Basis × Moment)
def records (xs : Causes) (g : Basis) (t : Moment) := (g,t) ∈ xs
def functional (xs : Causes) := ∀ g t u, records xs g t → records xs g u → t = u
def equalCauses (xs ys : Causes) := ∀ p, p ∈ xs ↔ p ∈ ys

theorem any_eq {xs ys : Causes} (h : equalCauses xs ys) (p : Basis × Moment → Bool) :
    xs.any p = ys.any p := by
  unfold equalCauses at h
  have a : xs.any p = true ↔ ys.any p = true := by simp only [List.any_eq_true,h]
  cases e : xs.any p <;> cases g : ys.any p <;> simp_all

theorem empty_eq {xs ys : Causes} (h : equalCauses xs ys) : xs.isEmpty = ys.isEmpty := by
  have a := any_eq h (fun _ => true)
  cases xs <;> cases ys <;> first | rfl | simp_all

theorem lookup_hit (xs : Causes) (g : Basis) (t : Moment) :
    xs.lookup g = some t → records xs g t := by
  induction xs with
  | nil => intro h;cases h
  | cons p xs ih =>
    obtain ⟨k,u⟩ := p
    simp only [List.lookup]
    split
    · rename_i h
      simp at h
      subst k
      intro e
      cases Option.some.inj e
      exact .head _
    exact fun h => List.Mem.tail _ (ih h)

theorem lookup_exact (xs : Causes) (ok : functional xs) (g : Basis) (t : Moment) :
    xs.lookup g = some t ↔ records xs g t := by
  refine ⟨lookup_hit xs g t,?_⟩
  intro m
  induction xs with
  | nil => cases m
  | cons p xs ih =>
    obtain ⟨k,u⟩ := p
    simp only [List.lookup]
    split
    · rename_i h
      simp at h
      subst k
      exact congrArg some (ok g u t (.head _) m)
    rename_i h
    apply ih (fun a b c l r => ok a b c (.tail _ l) (.tail _ r))
    rcases List.mem_cons.mp m with e|e
    · cases e; simp at h
    exact e

theorem lookup_eq {xs ys : Causes} (fx : functional xs) (fy : functional ys)
    (h : equalCauses xs ys) (g : Basis) : xs.lookup g = ys.lookup g := by
  have e (t : Moment) : xs.lookup g = some t ↔ ys.lookup g = some t := by
    rw [lookup_exact xs fx,lookup_exact ys fy]
    exact h _
  cases a : xs.lookup g with
  | some u => exact ((e u).mp a).symm
  | none =>
    cases b : ys.lookup g with
    | none => rfl
    | some v => have bad := (e v).mpr b; rw [a] at bad; cases bad

end Obligations.Audit.BookFinding
