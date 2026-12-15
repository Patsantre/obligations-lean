import Audit.BookPairTests
namespace Obligations.Audit.BookDispatch
open IndependentGuarantee IndependentGuarantee.Commencement
open Surety (Moment)
variable {K P : Type}

def le (a b : Moment) := a.day < b.day ∨ a.day = b.day ∧ a.withinDay ≤ b.withinDay

theorem trans {a b c : Moment} (ab : le a b) (bc : le b c) : le a c := by
  unfold le at *; omega

def add (a : Option Moment) (b : Moment) :=
  match a with
  | none => some b
  | some t => some (if b.before t then b else t)

def seen (pick : Entry K P → Bool) (xs : List (Entry K P)) (t : Moment) :=
  ∃ x ∈ xs, pick x = true ∧ x.atTime = t

def earliest (p : Moment → Prop) (result : Option Moment) :=
  match result with
  | none => ∀ t, ¬p t
  | some t => p t ∧ ∀ u, p u → le t u

theorem extend (a : Option Moment) (b : Moment) (p : Moment → Prop) (h : earliest p a) :
    earliest (fun u => p u ∨ b = u) (add a b) := by
  cases a with
  | none =>
    refine ⟨Or.inr rfl,?_⟩
    rintro u (hu|rfl)
    · exact False.elim (h u hu)
    simp [le]
  | some t =>
    obtain ⟨ht,minimal⟩ := h
    cases e : b.before t
    · simp [add,e,earliest]
      refine ⟨Or.inl ht,?_⟩
      rintro u (hu|rfl)
      · exact minimal u hu
      simp [Surety.Moment.before] at e; unfold le; omega
    simp [add,e,earliest]
    have bt : le b t := by simp [Surety.Moment.before] at e; unfold le; omega
    rintro u (hu|rfl)
    · exact trans bt (minimal u hu)
    simp [le]

def scan (pick : Entry K P → Bool) (xs : List (Entry K P)) (a : Option Moment) :=
  xs.foldl (fun prior e => if pick e then add prior e.atTime else prior) a

theorem scan_min (pick : Entry K P → Bool) (xs : List (Entry K P))
    (p : Moment → Prop) (a : Option Moment) (h : earliest p a) :
    earliest (fun u => p u ∨ seen pick xs u) (scan pick xs a) := by
  induction xs generalizing p a with
  | nil => simpa [scan,seen] using h
  | cons x xs ih =>
    cases e : pick x
    · simpa [seen,scan,e] using ih p a h
    simpa [seen,scan,e,or_assoc] using ih _ _ (extend a x.atTime p h)

end Obligations.Audit.BookDispatch
