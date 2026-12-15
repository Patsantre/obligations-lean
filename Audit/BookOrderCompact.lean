import Audit.BookOrderSearch
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]

open ParagraphFields
variable [DecidableEq K] (a : Observation K)

def report (f : K → Bool) : ParagraphFields.Report K (fun _ => Bool) :=
  fun k => if k ∈ keys a then some (f k) else none

def finiteTest : FiniteCharacter.Tests (V := fun _ => Bool) (accepts a) := by
  let candidates := (choices (keys a)).filter fun f => decide (amount a f = a.gross)
  refine FiniteCharacter.single _ (candidates.map (report a)) ?_
  intro f
  constructor
  · intro yes
    obtain ⟨g,m,agree⟩ := covers (keys a) f
    have ok := (local_amount a g f agree).trans yes
    refine ⟨_,List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,decide_eq_true ok⟩,rfl⟩,?_⟩
    intro k b h
    by_cases mem : k ∈ keys a
    · simpa [report,mem,agree k mem] using h
    simp [report,mem] at h
  rintro ⟨r,m,fit⟩
  obtain ⟨g,h,rfl⟩ := List.mem_map.mp m
  have yes : amount a g = a.gross := of_decide_eq_true (List.mem_filter.mp h).2
  exact (local_amount a f g (fun k m => fit k _ (if_pos m))).trans yes

variable (obs : I → Observation K)

theorem compact_orders :
    (∃ f, ∀ i, accepts (obs i) f) ↔ ∀ ids : List I, passes obs ids = true := by
  simp only [passes_exact]
  exact FiniteCharacter.compact (V := fun _ => Bool) (fun i => accepts (obs i))
    (fun i => finiteTest _)

theorem finite_orders (ids : List I) (cover : ∀ i, i ∈ ids) :
    passes obs ids = true ↔ ∃ f, ∀ i, accepts (obs i) f := by
  rw [passes_exact]
  exact ⟨fun ⟨f,h⟩ => ⟨f,fun i => h i (cover i)⟩,fun ⟨f,h⟩ => ⟨f,fun i _ => h i⟩⟩
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
