import Audit.BookOrderDecision
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
abbrev Event := Moment × Nat
abbrev Edge := Event × Event
abbrev Relation := Edge → Bool

structure Linear (r : Relation) : Prop where
  irrefl : ∀ a, r (a,a) = false
  total : ∀ a b, a ≠ b → r (a,b) = true ∨ r (b,a) = true
  trans : ∀ a b c, r (a,b) = true → r (b,c) = true → r (a,c) = true

theorem reverse {r : Relation} (h : Linear r) (a b : Event) (e : r (a,b) = true) :
    r (b,a) = false := by
  cases v : r (b,a) with
  | false => rfl
  | true =>
    have bad := h.trans _ _ _ e v
    rw [h.irrefl] at bad
    contradiction

def clocked (r : Relation) (x : Edge) : Bool :=
  x.1.1.before x.2.1 || (decide (x.1.1 = x.2.1) && r x)

def chronological (r : Relation) :=
  Linear r ∧ ∀ x : Edge, x.1.1.before x.2.1 = true → r x = true

theorem ordered {r : Relation} (h : Linear r) : chronological (clocked r) := by
  refine ⟨⟨?_,?_,?_⟩,fun x e => by simp [clocked,e]⟩
  · intro a
    simp [clocked,Moment.before,h.irrefl]
  · rintro ⟨⟨d,t⟩,i⟩ ⟨⟨e,u⟩,j⟩ ne
    have pair := h.total _ _ ne
    simp only [clocked,Moment.before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      Moment.mk.injEq]
    by_cases same : d = e ∧ t = u
    · exact pair.imp (fun a => .inr ⟨same,a⟩) (fun b => .inr ⟨⟨same.1.symm,same.2.symm⟩,b⟩)
    omega
  rintro ⟨⟨d,t⟩,i⟩ ⟨⟨e,u⟩,j⟩ ⟨⟨f,v⟩,k⟩
  simp only [clocked,Moment.before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Moment.mk.injEq]
  rintro (a|⟨a,p⟩) (b|⟨b,q⟩)
  · left; omega
  · left; omega
  · left; omega
  exact .inr ⟨by omega,h.trans _ _ _ p q⟩

def numeric (x : Edge) := decide (x.1.2 < x.2.2)
theorem fallback : Linear (clocked numeric) := by
  constructor
  · intro a; simp [clocked,numeric,Moment.before]
  · rintro ⟨⟨d,t⟩,i⟩ ⟨⟨e,u⟩,j⟩
    simp only [clocked,numeric,Moment.before,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,Moment.mk.injEq,Ne,Prod.mk.injEq]
    omega
  rintro ⟨⟨d,t⟩,i⟩ ⟨⟨e,u⟩,j⟩ ⟨⟨f,v⟩,k⟩
  simp only [clocked,numeric,Moment.before,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,Moment.mk.injEq]
  omega
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
