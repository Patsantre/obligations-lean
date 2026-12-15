import Audit.BookOrderBuild
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline

variable (obs : I → Observation Edge) (ids : List I)

def alternatives := (search obs ids).filter (possible (variables obs ids))
def feasible := !(alternatives obs ids).isEmpty

theorem included (i : I) (h : i ∈ ids) (k : Edge) (m : k ∈ keys (obs i)) :
    k ∈ variables obs ids := (member ..).mpr ((Composition.member_bind ..).mpr ⟨i,h,m⟩)

theorem realize (f : Relation) (m : f ∈ alternatives obs ids) :
    ∃ r, construct (variables obs ids) f = some r ∧ chronological r ∧
      (∀ i ∈ ids, accepts (obs i) r) ∧ ∀ x ∈ variables obs ids, r x = f x := by
  obtain ⟨yes,ok⟩ := List.mem_filter.mp m
  obtain ⟨r,eq,valid,hit⟩ := construct_ok _ _ ok
  refine ⟨r,eq,valid,?_,hit⟩
  intro i h
  exact (local_amount _ _ _ (fun k a => hit k (included obs ids i h k a))).trans
    (((found ..).mp yes).2 i h)

theorem represent (r : Relation) (ok : chronological r) (h : ∀ i ∈ ids, accepts (obs i) r) :
    ∃ f ∈ alternatives obs ids, ∀ x ∈ variables obs ids, f x = r x := by
  obtain ⟨f,m,eq⟩ := represented _ _ _ h
  exact ⟨f,List.mem_filter.mpr ⟨m,agrees _ _ r ok (fun x mem => (eq x mem).symm)⟩,eq⟩

theorem feasible_exact :
    feasible obs ids = true ↔ ∃ r, chronological r ∧ ∀ i ∈ ids, accepts (obs i) r := by
  have someChoice : feasible obs ids = true ↔ ∃ f, f ∈ alternatives obs ids := by
    unfold feasible
    cases alternatives obs ids with
    | nil => simp [List.isEmpty]
    | cons x xs => exact iff_of_true rfl ⟨x,.head _⟩
  rw [someChoice]
  constructor
  · rintro ⟨f,m⟩
    obtain ⟨r,_,ok,all,_⟩ := realize obs ids f m
    exact ⟨r,ok,all⟩
  rintro ⟨r,ok,h⟩
  obtain ⟨f,m,_⟩ := represent obs ids r ok h
  exact ⟨f,m⟩
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
