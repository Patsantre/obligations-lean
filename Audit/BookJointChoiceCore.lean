import Audit.BookJointChoiceTests
namespace Obligations.Audit.BookJointChoice
open BookText ParagraphFields
variable {E J : Type}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable [DecidableEq E] (rows : J → List (Content E))

def viable (js : List J) := ∃ seen, ∀ j ∈ js, covers seen (rows j)
def essential (js : List J) (i : J) :=
  ∃ seen, ∀ j ∈ js, j ≠ i → covers seen (rows j)

theorem viable_iff (js : List J) :
    viable rows js ↔ solve (js.map rows) ≠ [] := by
  simp [successful,viable]

def shrink (keep : List J) : List J → List J
  | [] => keep
  | j :: rest =>
    if solve ((keep ++ rest).map rows) = [] then shrink keep rest
    else shrink (j :: keep) rest

theorem mem_cat (j : J) (xs ys : List J) : j ∈ xs ++ ys ↔ j ∈ xs ∨ j ∈ ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,or_assoc]

theorem reduce (keep rest : List J) (bad : ¬ viable rows (keep ++ rest))
    (need : ∀ i ∈ keep, essential rows (keep ++ rest) i) :
    let core := shrink rows keep rest
    (∀ i ∈ core, i ∈ keep ++ rest) ∧ ¬ viable rows core ∧
      ∀ i ∈ core, essential rows core i := by
  induction rest generalizing keep with
  | nil => simp [shrink] at *; exact ⟨bad,need⟩
  | cons j rest ih =>
    simp only [shrink]
    split
    next dead =>
      have sub (i : J) (m : i ∈ keep ++ rest) : i ∈ keep ++ j::rest := by
        simp [mem_cat] at m ⊢
        exact m.imp_right Or.inr
      have n : ∀ i ∈ keep, essential rows (keep ++ rest) i := by
        intro i m
        obtain ⟨s,h⟩ := need i m
        exact ⟨s,fun k mk => h k (sub k mk)⟩
      obtain ⟨inc,b,v⟩ := ih keep (fun yes => (viable_iff rows _).mp yes dead) n
      exact ⟨fun i m => sub i (inc i m),b,v⟩
    next live =>
      have eq (i : J) : i ∈ (j::keep) ++ rest ↔ i ∈ keep ++ j::rest := by
        simp [mem_cat,or_assoc,or_left_comm,or_comm]
      have n : ∀ i ∈ j::keep, essential rows ((j::keep) ++ rest) i := by
        intro i m
        rcases List.mem_cons.mp m with rfl|old
        · obtain ⟨s,h⟩ := (viable_iff rows _).mpr live
          refine ⟨s,fun k mk ne => h k ?_⟩
          simpa [mem_cat,ne] using mk
        obtain ⟨s,h⟩ := need i old
        exact ⟨s,fun k mk => h k ((eq k).mp mk)⟩
      have fail : ¬ viable rows ((j::keep) ++ rest) := by
        rintro ⟨s,h⟩
        exact bad ⟨s,fun i m => h i ((eq i).mpr m)⟩
      obtain ⟨inc,b,v⟩ := ih (j::keep) fail n
      exact ⟨fun i m => (eq i).mp (inc i m),b,v⟩

def diagnose (js : List J) : List (Content E) ⊕ List J :=
  match solve (js.map rows) with
  | [] => .inr (shrink rows [] js)
  | xs :: _ => .inl xs

theorem certificate (js : List J) :
    match diagnose rows js with
    | .inl xs =>
      ∀ j ∈ js, covers (fun e => Content.perform e ∈ xs) (rows j)
    | .inr core =>
      (∀ i ∈ core, i ∈ js) ∧ ¬ viable rows core ∧
        ∀ i ∈ core, essential rows core i := by
  unfold diagnose
  cases h : solve (js.map rows) with
  | nil =>
    apply reduce rows [] js
    · exact fun yes => (viable_iff rows _).mp yes h
    · simp
  | cons xs ys =>
    have m : xs ∈ solve (js.map rows) := by simp [h]
    obtain ⟨pick,valid⟩ := List.mem_filter.mp m
    exact fun j hj => (select _ _).mp ⟨xs,pick,(checked _).mp valid⟩ _
      (List.mem_map.mpr ⟨j,hj,rfl⟩)

theorem minimalFailure :
    (¬ ∃ seen, ∀ j, covers seen (rows j)) ↔
      ∃ core, ¬ viable rows core ∧ ∀ i ∈ core, essential rows core i := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    apply no
    rw [finite]
    intro js bad
    obtain ⟨_,impossible,minimal⟩ := reduce rows [] js
      (fun yes => (viable_iff rows _).mp yes bad) (by simp)
    exact none ⟨_,impossible,minimal⟩
  rintro ⟨core,bad,_⟩ ⟨seen,h⟩
  exact bad ⟨seen,fun j _ => h j⟩

end Obligations.Audit.BookJointChoice
