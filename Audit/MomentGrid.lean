import Obligations.SuretyExtinction

namespace Obligations.Audit.MomentGrid
open Surety (Moment)

def after (t : Moment) : Moment := ⟨t.day,t.withinDay+1⟩

def grid : List Moment → List Moment
  | [] => [⟨0,0⟩]
  | t::ts => t :: after t :: grid ts

def best (d a b : Moment) :=
  if d.before a then b else if b.before a then a else b

def floor (d : Moment) : List Moment → Moment
  | [] => ⟨0,0⟩
  | x::xs => best d x (floor d xs)

theorem maximal (d : Moment) (xs : List Moment) :
    d.before (floor d xs) = false ∧
    (∀ x ∈ xs, d.before x = false → (floor d xs).before x = false) ∧
    (⟨0,0⟩ ∈ xs → floor d xs ∈ xs) := by
  induction xs with
  | nil => simp [floor,Moment.before]
  | cons a xs ih =>
    obtain ⟨le,upper,mem⟩ := ih
    rw [floor,best]
    split
    · rename_i h
      refine ⟨le,?_,?_⟩
      · intro x hx bound
        rcases List.mem_cons.mp hx with rfl|m
        · simp [h] at bound
        exact upper x m bound
      · intro m
        rcases List.mem_cons.mp m with rfl|m
        · simp [Moment.before] at h; omega
        exact .tail _ (mem m)
    rename_i h
    split
    · rename_i lt
      refine ⟨by simpa using h,?_,fun _ => .head _⟩
      intro x hx bound
      rcases List.mem_cons.mp hx with rfl|m
      · simp [Moment.before]
      have lu := upper x m bound
      simp [Moment.before] at lu lt ⊢
      omega
    · rename_i ge
      refine ⟨le,?_,?_⟩
      · intro x hx bound
        rcases List.mem_cons.mp hx with rfl|m
        · simpa using ge
        exact upper x m bound
      · intro m
        rcases List.mem_cons.mp m with rfl|m
        · have zero : floor d xs = ⟨0,0⟩ ∨ floor d xs ∈ xs := by
            clear upper mem le h ge m
            induction xs with
            | nil => exact .inl rfl
            | cons y ys ih =>
              rw [floor,best]
              split
              · exact Or.imp_right (fun k => .tail _ k) ih
              split
              · exact .inr (.head _)
              exact Or.imp_right (fun k => .tail _ k) ih
          exact List.mem_cons.mpr zero
        exact .tail _ (mem m)

def project (ts : List Moment) (d : Moment) := floor d (grid ts)

theorem member (ts : List Moment) (d : Moment) : project ts d ∈ grid ts := by
  apply (maximal d (grid ts)).2.2
  induction ts with
  | nil => exact .head _
  | cons _ _ ih => exact .tail _ (.tail _ ih)

theorem compare (ts : List Moment) (d t : Moment) (h : t ∈ ts) :
    (project ts d).before t = d.before t ∧ t.before (project ts d) = t.before d := by
  have pair : t ∈ grid ts ∧ after t ∈ grid ts := by
    induction ts with
    | nil => cases h
    | cons x xs ih =>
      rcases List.mem_cons.mp h with rfl|m
      · exact ⟨.head _,.tail _ (.head _)⟩
      exact ⟨.tail _ (.tail _ (ih m).1),.tail _ (.tail _ (ih m).2)⟩
  unfold project
  obtain ⟨le,all,_⟩ := maximal d (grid ts)
  have a := all t pair.1
  have b := all (after t) pair.2
  constructor <;> apply Bool.eq_iff_iff.mpr <;> simp [after,Moment.before] at a b le ⊢ <;> omega

end Obligations.Audit.MomentGrid
