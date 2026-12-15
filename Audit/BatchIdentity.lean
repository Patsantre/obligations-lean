import Audit.BatchStages

namespace Obligations.Audit.BatchIdentity
open Setoff Discharge
open Surety (Moment)
variable {P : Type} [DecidableEq P]

private theorem missing {α : Type} (p : α → Bool) (xs : List α) (h : xs.find? p = none)
    (x : α) (m : x ∈ xs) : p x = false := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    cases e : p y with
    | true => simp [List.find?,e] at h
    | false =>
      rcases List.mem_cons.mp m with rfl | rest
      · exact e
      exact ih (by simpa [List.find?,e] using h) rest

private theorem two (ns : List (Notice P)) (n m : Notice P) (x : n ∈ ns) (y : m ∈ ns)
    (same : m.id = n.id) (diff : m ≠ n) :
    1 < ((ns.map (·.id)).filter (· == n.id)).length := by
  have one (xs : List (Notice P)) (p : Notice P) (h : p ∈ xs) (id : p.id = n.id) :
      0 < ((xs.map (·.id)).filter (· == n.id)).length := by
    have mem : p.id ∈ (xs.map (·.id)).filter (· == n.id) :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem _ h,by simp [id]⟩
    cases t : (xs.map (·.id)).filter (· == n.id) <;> simp [t] at mem ⊢
  induction ns with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp x with rfl | u
    · have h := one xs m ((List.mem_cons.mp y).resolve_left diff) same
      simp [List.filter]; omega
    rcases List.mem_cons.mp y with rfl | v
    · have h := one xs n u rfl
      simp [List.filter,same]; omega
    have h := ih u v
    cases e : a.id == n.id <;> simp [List.filter,e] <;> omega

theorem unique (b : Book String P) (ns : List (Notice P)) (seen : Moment) (xs : List (Stage P))
    (plan : noticeStages b ns seen = .ok xs) (n m : Notice P) (x : n ∈ ns) (y : m ∈ ns)
    (same : m.id = n.id) : m = n := by
  simp only [noticeStages,collectStages] at plan
  split at plan
  · contradiction
  rename_i h
  have check : ns.eraseDups.find? (fun a =>
      ((ns.eraseDups.map (·.id)).filter (· == a.id)).length > 1) = none := by
    cases e : ns.eraseDups.find? (fun a =>
      ((ns.eraseDups.map (·.id)).filter (· == a.id)).length > 1)
    · rfl
    exact False.elim (h _ e)
  have nx := (PublicActRegister.erase_members ..).mpr x
  have ny := (PublicActRegister.erase_members ..).mpr y
  have le := missing _ _ check n nx
  by_cases eq : m = n
  · exact eq
  have lt := two _ n m nx ny same eq
  simp [lt] at le

end Obligations.Audit.BatchIdentity
