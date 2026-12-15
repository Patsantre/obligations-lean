import Audit.BookOrderBoundary
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices


variable (xs : List (Offer P))
abbrev Register (P : Type) := Debt String → Nat → Option (Title P)

def accurate (f : Register P) := ∀ d u t, f d u = some t ↔ wins xs d u t
def totalOn (f : Register P) (x : Offer P) :=
  ∀ u, active x.debt u x → ∃ t, f x.debt u = some t
def honors (f : Register P) (x : Offer P) :=
  ∀ u, active x.debt u x → f x.debt u = some x.title

def checkAt (x : Offer P) (target : Option (Title P)) :=
  (marks xs).all fun k => if active x.debt k x then
    match target with
    | none => (owner xs x.debt k).isSome
    | some t => decide (owner xs x.debt k = some t)
    else true

theorem marked_iff (x : Offer P) (m : x ∈ xs) (target : Option (Title P)) :
    checkAt xs x target = true ↔
      ∀ u, active x.debt u x → ∃ t, owner xs x.debt u = some t ∧
        (target = none ∨ target = some t) := by
  have point (k : Nat) :
      (match target with
       | none => (owner xs x.debt k).isSome
       | some t => decide (owner xs x.debt k = some t)) = true ↔
        ∃ t, owner xs x.debt k = some t ∧ (target = none ∨ target = some t) := by
    cases target <;> cases owner xs x.debt k <;> simp [eq_comm]
  rw [checkAt,List.all_eq_true]
  constructor
  · intro test u a
    have h := test _ (marked xs u)
    rw [if_pos ((stable xs x.debt u x m).mp a),point] at h
    obtain ⟨t,eq,b⟩ := h
    exact ⟨t,(fixed_owner ..).mpr eq,b⟩
  intro all k _
  split
  · exact (point k).mpr (all k (by assumption))
  rfl

theorem total_iff (x : Offer P) (m : x ∈ xs) :
    checkAt xs x none = true ↔ totalOn (owner xs) x := by
  simp [marked_iff xs x m,totalOn]

theorem honors_iff (x : Offer P) (m : x ∈ xs) :
    checkAt xs x (some x.title) = true ↔ honors (owner xs) x := by
  simp [marked_iff xs x m,honors]
  constructor
  · intro h u a
    obtain ⟨_,eq,rfl⟩ := h u a
    exact eq
  exact fun h u a => ⟨_,h u a,rfl⟩

theorem canonical (f : Register P) (ok : accurate xs f) : f = owner xs := by
  funext d u
  cases h : f d u with
  | none =>
    cases e : owner xs d u with
    | none => rfl
    | some t =>
      have bad := (ok d u t).mpr ((owner_exact ..).mp e)
      rw [h] at bad
      contradiction
  | some t => exact ((owner_exact ..).mpr ((ok d u t).mp h)).symm
end Slices
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
