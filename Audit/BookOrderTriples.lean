import Audit.BookOrderTimeline
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline

abbrev Triple := Event × Event × Event

def valid (t : Triple) (r : Relation) :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  r (a,a) = false ∧
  (a ≠ b → r (a,b) = true ∨ r (b,a) = true) ∧
  (r (a,b) = true → r (b,c) = true → r (a,c) = true) ∧
  (a.1.before b.1 = true → r (a,b) = true)

theorem triples (r : Relation) : (∀ t, valid t r) ↔ chronological r := by
  constructor
  · intro h
    exact ⟨⟨fun a => (h (a,a,a)).1,fun a b => (h (a,b,a)).2.1,
      fun a b c => (h (a,b,c)).2.2.1⟩,fun x => (h (x.1,x.2,x.1)).2.2.2⟩
  rintro ⟨lin,clock⟩ ⟨a,b,c⟩
  exact ⟨lin.irrefl a,lin.total a b,lin.trans a b c,clock (a,b)⟩

def cells (t : Triple) : List Edge :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  [(a,a),(a,b),(b,a),(b,c),(a,c)]

theorem local_test (t : Triple) (f g : Relation) (same : ∀ x ∈ cells t, f x = g x) :
    valid t f ↔ valid t g := by
  obtain ⟨a,b,c⟩ := t
  simp only [valid,same (a,a) (by simp [cells]),same (a,b) (by simp [cells]),
    same (b,a) (by simp [cells]),same (b,c) (by simp [cells]),same (a,c) (by simp [cells])]

noncomputable def test (t : Triple) : FiniteCharacter.Tests (V := fun _ => Bool) (valid t) := by
  letI : ∀ f, Decidable (valid t f) := fun _ => Classical.propDecidable _
  let good := (choices (cells t)).filter fun f => decide (valid t f)
  let entry : Relation → ParagraphFields.Report Edge (fun _ => Bool) :=
    fun f x => if x ∈ cells t then some (f x) else none
  refine FiniteCharacter.single _ (good.map entry) ?_
  intro f
  constructor
  · intro ok
    obtain ⟨g,m,agree⟩ := covers (cells t) f
    have pass := (local_test _ _ _ agree).mpr ok
    refine ⟨_,List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,decide_eq_true pass⟩,rfl⟩,?_⟩
    intro x v eq
    by_cases h : x ∈ cells t
    · simpa [entry,h,agree x h] using eq
    simp [entry,h] at eq
  rintro ⟨e,m,hit⟩
  obtain ⟨g,h,rfl⟩ := List.mem_map.mp m
  exact (local_test t f g (fun x mem => hit _ _ (if_pos mem))).mpr
    (of_decide_eq_true (List.mem_filter.mp h).2)
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
