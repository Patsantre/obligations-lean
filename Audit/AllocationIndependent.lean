import Audit.AllocationScoped
import Audit.AllocationBook

namespace Obligations.Audit.AllocationIndependent
open Consistency Composition AllocationSearch AllocationUses AllocationGroups AllocationScoped
open ReturnCapacity (sum_eq distinct)
variable {I H R J : Type} [DecidableEq I]

theorem glue (gs : List (Group I)) (d : distinct (fields gs))
    (p : Group I → (I → Nat) → Prop)
    (stable : ∀ g x y, (∀ i ∈ g.1, x i = y i) → p g x → p g y)
    (each : ∀ g ∈ gs, ∃ x, p g x) : ∃ x, ∀ g ∈ gs, p g x := by
  induction gs with
  | nil => exact ⟨fun _ => 0,by simp⟩
  | cons g gs ih =>
    obtain ⟨_,r,dis⟩ := separate g.1 (fields gs) d
    obtain ⟨x,h⟩ := each g (.head _)
    obtain ⟨y,k⟩ := ih r (fun u m => each u (.tail _ m))
    refine ⟨fun i => if i ∈ g.1 then x i else y i,?_⟩
    intro u m
    rcases List.mem_cons.mp m with rfl | t
    · exact stable _ _ _ (fun i mi => (if_pos mi).symm) h
    · exact stable _ _ _ (fun i mi => (if_neg (dis i (subset gs u t i mi))).symm) (k u t)

theorem covered (gs : List (Group I)) (i : I) (m : i ∈ fields gs) :
    ∃ g ∈ gs, i ∈ g.1 := by
  induction gs with
  | nil => contradiction
  | cons g gs ih =>
    rw [fields,member_append] at m
    rcases m with h | h
    · exact ⟨_,.head _,h⟩
    obtain ⟨u,t,k⟩ := ih h
    exact ⟨u,.tail _ t,k⟩

theorem transport (ids : List I) (b : Bounds I) (x y : I → Nat)
    (eq : ∀ i ∈ ids, x i = y i) (fit : Fits ids b x) : Fits ids b y :=
  fun i m => (eq i m) ▸ fit i m

variable (gs : List (Group I)) (base : Bounds I) (a : Assessment H R)
variable (scope : J → Group I) (uses : J → Use I H R)

def part (g : Group I) (j : {j // scope j = g}) := uses j.val
def book (j : J) := localize base (scope j) (uses j)

theorem independent (d : distinct (fields gs)) (mem : ∀ j, scope j ∈ gs) :
    (∃ x, Full gs base a (book base scope uses) x) ↔
      ∀ g ∈ gs, ∃ x, Joint g.1 g.2 base a (part scope uses g) x := by
  constructor
  · rintro ⟨x,bal,w⟩ g m
    obtain ⟨fit,_,all⟩ := (AllocationUses.lift ..).mpr w
    refine ⟨x,fun i h => fit i (subset gs g m i h),bal g m,?_⟩
    rintro ⟨j,rfl⟩ h
    obtain ⟨v,hv,f⟩ := all j h
    exact ⟨v,hv,(inside gs base _ m x fit _).mp f⟩
  intro each
  have stable (g : Group I) (x y : I → Nat) (eq : ∀ i ∈ g.1, x i = y i)
      (h : Joint g.1 g.2 base a (part scope uses g) x) :
      Joint g.1 g.2 base a (part scope uses g) y := by
    refine ⟨transport _ _ _ _ eq h.1,(sum_eq _ _ _ eq).symm.trans h.2.1,?_⟩
    intro j on
    obtain ⟨v,w,f⟩ := h.2.2 j on
    exact ⟨v,w,transport _ _ _ _ eq f⟩
  obtain ⟨x,all⟩ := glue gs d _ stable each
  have bal : Balanced gs x := fun g m => (all g m).2.1
  have fit : Fits (fields gs) base x := by
    intro i m
    obtain ⟨g,t,h⟩ := covered gs i m
    exact (all g t).1 i h
  refine ⟨x,bal,(AllocationUses.lift ..).mp ⟨fit,total gs x bal,?_⟩⟩
  intro j on
  obtain ⟨v,w,f⟩ := (all _ (mem j)).2.2 ⟨j,rfl⟩ on
  exact ⟨v,w,(inside gs base _ (mem j) x fit _).mpr f⟩

theorem registry (d : distinct (fields gs)) (mem : ∀ j, scope j ∈ gs)
    (std : ∀ j, AllocationBook.Standard (scope j).1 base a (uses j)) :
    (∃ x, Full gs base a (book base scope uses) x) ↔
      ∀ g ∈ gs, ∀ js : List {j // scope j = g}, js.length ≤ max 3 (2 * g.1.length) →
        AllocationCoordinates.Together g.1 g.2 base a (part scope uses g) js := by
  rw [independent gs base a scope uses d mem]
  apply forall_congr'
  intro g
  apply forall_congr'
  intro _
  rw [← AllocationBook.complete]
  apply AllocationBook.registry
  rintro ⟨j,rfl⟩
  exact std j

end Obligations.Audit.AllocationIndependent
