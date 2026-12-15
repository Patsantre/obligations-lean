import Audit.BookOrderTriples
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline

variable (obs : I → Observation Edge)

def condition : I ⊕ Triple → Relation → Prop
  | .inl i => accepts (obs i)
  | .inr t => valid t

noncomputable def tests (i : I ⊕ Triple) :
    FiniteCharacter.Tests (V := fun _ => Bool) (condition obs i) := by
  cases i with
  | inl i => exact finiteTest (obs i)
  | inr t => exact test t

def project : List (I ⊕ Triple) → List I
  | [] => []
  | .inl i :: xs => i :: project xs
  | .inr _ :: xs => project xs

theorem included_left (xs : List (I ⊕ Triple)) (i : I) (m : .inl i ∈ xs) :
    i ∈ project xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases a with
    | inl j =>
      rcases List.mem_cons.mp m with e|tail
      · cases e; exact .head _
      exact .tail _ (ih tail)
    | inr t => exact ih ((List.mem_cons.mp m).resolve_left (by simp))

theorem global_exact :
    (∃ r, chronological r ∧ ∀ i, accepts (obs i) r) ↔
      ∀ ids : List I, feasible obs ids = true := by
  constructor
  · rintro ⟨r,h,ok⟩ ids
    exact (feasible_exact ..).mpr ⟨r,h,fun i _ => ok i⟩
  intro small
  have fin : FiniteCharacter.finiteCases (condition obs) := by
    intro xs
    obtain ⟨r,ok,pass⟩ := (feasible_exact ..).mp (small (project xs))
    refine ⟨r,?_⟩
    rintro (i|t) m
    · exact pass i (included_left xs i m)
    exact (triples _).mpr ok t
  obtain ⟨r,h⟩ := (FiniteCharacter.compact _ (tests obs)).mpr fin
  exact ⟨r,(triples _).mp (fun t => h (.inr t)),fun i => h (.inl i)⟩
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
