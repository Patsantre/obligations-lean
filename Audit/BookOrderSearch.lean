import Audit.BookOrderChoices
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]

variable [DecidableEq K]
def distinct : List K → List K
  | [] => []
  | k :: ks => if k ∈ ks then distinct ks else k :: distinct ks

theorem member (ks : List K) (j : K) : j ∈ distinct ks ↔ j ∈ ks := by
  induction ks with
  | nil => simp [distinct]
  | cons k ks ih =>
    rw [distinct]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun e => e.elim (fun eq => eq.symm ▸ h) id⟩
    simp only [List.mem_cons,ih]

variable (obs : I → Observation K) (ids : List I)
def variables := distinct (ids.bind fun i => keys (obs i))

def search := (choices (variables obs ids)).filter fun f =>
  ids.all fun i => decide (amount (obs i) f = (obs i).gross)

theorem found (g : K → Bool) : g ∈ search obs ids ↔
    g ∈ choices (variables obs ids) ∧ ∀ i ∈ ids, accepts (obs i) g := by
  simp only [search,List.mem_filter,List.all_eq_true,decide_eq_true_eq,accepts]

theorem represented (f : K → Bool) (pass : ∀ i ∈ ids, accepts (obs i) f) :
    ∃ g ∈ search obs ids, ∀ k ∈ variables obs ids, g k = f k := by
  obtain ⟨g,m,agree⟩ := covers (variables obs ids) f
  refine ⟨g,(found ..).mpr ⟨m,?_⟩,agree⟩
  intro i hi
  refine (local_amount _ _ _ ?_).trans (pass i hi)
  intro k hk
  exact agree _ ((member ..).mpr ((Composition.member_bind ..).mpr ⟨i,hi,hk⟩))

def passes := !(search obs ids).isEmpty

theorem passes_exact : passes obs ids = true ↔ ∃ f, ∀ i ∈ ids, accepts (obs i) f := by
  have yes : passes obs ids = true ↔ ∃ g, g ∈ search obs ids := by
    unfold passes
    cases search obs ids with
    | nil => simp [List.isEmpty]
    | cons x xs => exact iff_of_true rfl ⟨x,.head _⟩
  rw [yes]
  constructor
  · rintro ⟨g,m⟩
    exact ⟨g,((found ..).mp m).2⟩
  rintro ⟨f,ok⟩
  obtain ⟨g,m,_⟩ := represented _ _ f ok
  exact ⟨g,m⟩
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
