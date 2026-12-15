import Audit.BookTextTests
import Audit.BookSlotTests
namespace Obligations.Audit.BookJointChoice
open BookText ParagraphFields
variable {E J : Type}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def covers (seen : E → Prop) (xs : List (Content E)) :=
  ∃ x ∈ xs, Content.Respected seen x

def picks : List (List (Content E)) → List (List (Content E))
  | [] => [[]]
  | xs :: rest => xs.bind fun x => (picks rest).map (x :: ·)

def obeys (seen : E → Prop) (xs : List (Content E)) :=
  ∀ x ∈ xs, Content.Respected seen x

theorem bind_mem {X Y : Type} {xs : List X} {f : X → List Y} {y : Y} :
    y ∈ xs.bind f ↔ ∃ x ∈ xs, y ∈ f x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change y ∈ f x ++ xs.bind f ↔ _
    have cat (as bs : List Y) : y ∈ as ++ bs ↔ y ∈ as ∨ y ∈ bs := by
      induction as with
      | nil => simp
      | cons a t e => simp [e,or_assoc]
    simp [cat,ih]

theorem select (seen : E → Prop) (rows : List (List (Content E))) :
    (∃ xs ∈ picks rows, obeys seen xs) ↔ ∀ row ∈ rows, covers seen row := by
  induction rows with
  | nil => simp [picks,obeys]
  | cons row rest ih =>
    rw [List.forall_mem_cons,← ih]
    constructor
    · rintro ⟨xs,m,ok⟩
      obtain ⟨x,h,u⟩ := bind_mem.mp m
      obtain ⟨ys,g,rfl⟩ := List.mem_map.mp u
      exact ⟨⟨x,h,ok x (by simp)⟩,ys,g,fun y j => ok y (by simp [j])⟩
    rintro ⟨⟨x,h,v⟩,ys,g,ok⟩
    refine ⟨x::ys,bind_mem.mpr ⟨x,h,List.mem_map.mpr ⟨ys,g,rfl⟩⟩,?_⟩
    intro y j
    rcases List.mem_cons.mp j with rfl|u
    · exact v
    exact ok y u

variable [DecidableEq E]

def flip : Content E → Content E
  | .perform e => .refrain e
  | .refrain e => .perform e

def avoids (xs : List (Content E)) := xs.all fun x => decide (flip x ∉ xs)
def solve (rows : List (List (Content E))) := (picks rows).filter avoids

theorem checked (xs : List (Content E)) :
    avoids xs = true ↔ obeys (fun e => Content.perform e ∈ xs) xs := by
  simp [avoids,List.all_eq_true]
  constructor
  · intro h c m
    cases c with
    | perform => exact m
    | refrain => exact h _ m
  intro h c m
  cases c with
  | perform e => exact fun g => h (.refrain e) g m
  | refrain e => exact h _ m

theorem successful (rows : List (List (Content E))) :
    solve rows ≠ [] ↔ ∃ seen, ∀ row ∈ rows, covers seen row := by
  constructor
  · intro nonempty
    obtain ⟨xs,m⟩ : ∃ xs, xs ∈ solve rows := by
      cases h : solve rows with
      | nil => exact False.elim (nonempty h)
      | cons x ys => exact ⟨x,by simp⟩
    obtain ⟨p,h⟩ := List.mem_filter.mp m
    exact ⟨_,(select _ rows).mp ⟨xs,p,(checked _).mp h⟩⟩
  rintro ⟨seen,h⟩ bad
  obtain ⟨xs,m,ok⟩ := (select seen rows).mpr h
  have yes : avoids xs = true := by
    apply (checked _).mpr
    intro c b
    cases c with
    | perform => exact b
    | refrain e => exact fun g => ok _ b (ok _ g)
  have incl : xs ∈ solve rows := List.mem_filter.mpr ⟨m,yes⟩
  simp [bad] at incl

end Obligations.Audit.BookJointChoice
