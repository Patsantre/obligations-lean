import Audit.CreditMoneyScan

namespace Obligations.Audit.CreditMoneyDiagnostics
open CreditMoneyCatalog CreditMoneyScan
variable {P : Type} [DecidableEq P]

def collect (f : A → Option B) : List A → List B
  | [] => []
  | x::xs => match f x with
    | none => collect f xs
    | some e => e :: collect f xs

theorem member (f : A → Option B) (xs : List A) (e : B) :
    e ∈ collect f xs ↔ ∃ x ∈ xs, f x = some e := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    cases h : f x <;> simp [collect,h,ih]
    rw [eq_comm]

def faults (xs : List (Slice P)) :=
  xs.bind fun x => collect (missing x) (keys xs)

theorem reported (xs : List (Slice P)) (e : Fault P) :
    e ∈ faults xs ↔ ∃ x ∈ xs, ∃ k ∈ keys xs, missing x k = some e := by
  simp only [faults,Consistency.Composition.member_bind,member]

theorem exact (xs : List (Slice P)) :
    faults xs = [] ↔ scan xs = none := by
  rw [List.eq_nil_iff_forall_not_mem,complete]
  constructor
  · intro no x m k h
    apply (success ..).mp
    cases e : missing x k with
    | none => rfl
    | some issue => exact False.elim (no issue ((reported ..).mpr ⟨x,m,k,h,e⟩))
  intro ok e mem
  obtain ⟨x,m,k,h,someEq⟩ := (reported ..).mp mem
  rw [(success ..).mpr (ok x m k h)] at someEq
  contradiction

end Obligations.Audit.CreditMoneyDiagnostics
