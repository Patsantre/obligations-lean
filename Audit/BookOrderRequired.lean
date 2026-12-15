import Audit.BookOrderPortfolio
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline

variable (obs : I → Observation Edge) (ids : List I) (required : List Edge)

def constrained :=
  (search obs ids).any fun f =>
    let g : Relation := fun e => if e ∈ required then true else f e
    (variables obs ids).all (fun e => g e == f e) &&
      possible (required ++ variables obs ids) g

theorem constrained_exact :
    constrained obs ids required = true ↔
      ∃ r, chronological r ∧ (∀ i ∈ ids, accepts (obs i) r) ∧ ∀ e ∈ required, r e = true := by
  simp only [constrained,List.any_eq_true,Bool.and_eq_true,List.all_eq_true,
    beq_iff_eq,possible_exact]
  constructor
  · rintro ⟨f,mem,matchVar,r,c,same⟩
    refine ⟨r,c,?_,fun e m => (same _ (List.mem_append_of_mem_left _ m)).trans (if_pos m)⟩
    intro i hi
    refine (local_amount _ _ _ ?_).trans (((found ..).mp mem).2 i hi)
    intro k hk
    have m := included obs ids i hi k hk
    exact (same _ (List.mem_append_of_mem_right _ m)).trans (matchVar k m)
  rintro ⟨r,c,all,req⟩
  obtain ⟨f,mem,same⟩ := represented obs ids r all
  refine ⟨f,mem,?_,r,c,?_⟩
  · intro e m
    split
    · rename_i h
      exact ((same e m).trans (req e h)).symm
    rfl
  intro e m
  split
  · exact req e (by assumption)
  rename_i h
  apply Eq.symm
  apply same
  clear req
  induction required with
  | nil => exact m
  | cons x xs ih =>
    simp only [List.cons_append,List.mem_cons] at m h
    exact ih (m.resolve_left (fun eq => h (.inl eq))) (fun z => h (.inr z))

def sequenceEdges : List Event → List Edge
  | [] => []
  | x :: xs => xs.map (fun y => (x,y)) ++ sequenceEdges xs
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
