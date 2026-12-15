import Audit.BookOrderMixedSearch
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

def passesOne (c : Constraint) (r : Relation) := c.run r = true
def probe (c : Constraint) : FiniteCharacter.Tests (V := fun _ => Bool) (passesOne c) := by
  let good := (choices c.reads).filter c.run
  let entry : Relation → ParagraphFields.Report Edge (fun _ => Bool) :=
    fun f x => if x ∈ c.reads then some (f x) else none
  refine FiniteCharacter.single _ (good.map entry) ?_
  intro f
  constructor
  · intro ok
    obtain ⟨g,m,agree⟩ := covers c.reads f
    have pass := (c.stable g f agree).trans ok
    refine ⟨_,List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,pass⟩,rfl⟩,?_⟩
    intro x v eq
    by_cases h : x ∈ c.reads
    · simpa [entry,h,agree x h] using eq
    simp [entry,h] at eq
  rintro ⟨e,m,hit⟩
  obtain ⟨g,h,rfl⟩ := List.mem_map.mp m
  exact (c.stable f g (fun x mem => hit _ _ (if_pos mem))).trans (List.mem_filter.mp h).2

variable (cs : I → Constraint)
def condition : I ⊕ Triple → Relation → Prop
  | .inl i => passesOne (cs i)
  | .inr t => valid t

theorem compact :
    (∃ r, chronological r ∧ ∀ i, (cs i).run r = true) ↔
      ∀ ids : List I, solve cs ids = true := by
  constructor
  · rintro ⟨r,h,ok⟩ ids
    exact (solve_exact ..).mpr ⟨r,h,fun i _ => ok i⟩
  intro small
  have fin : FiniteCharacter.finiteCases (condition cs) := by
    intro xs
    obtain ⟨r,ok,pass⟩ := (solve_exact ..).mp (small (project xs))
    refine ⟨r,?_⟩
    rintro (i|t) m
    · exact pass i (included_left xs i m)
    exact (triples _).mpr ok t
  let tests : ∀ i, FiniteCharacter.Tests (V := fun _ => Bool) (condition cs i) :=
    fun i => match i with
      | .inl k => probe (cs k)
      | .inr t => test t
  obtain ⟨r,h⟩ := (FiniteCharacter.compact _ tests).mpr fin
  exact ⟨r,(triples _).mp (fun t => h (.inr t)),fun i => h (.inl i)⟩

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
