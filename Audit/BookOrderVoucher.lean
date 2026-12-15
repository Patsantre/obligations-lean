import Audit.BookOrderUnitExample
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
open Subsidiary (Portion)

abbrev DebtId := Events.Debt String
abbrev Key := DebtId × (Nat ⊕ String)

inductive Payee (P : Type) where
  | lot
  | seller (party : P)
  | other (party : P)
  deriving DecidableEq

structure Record (P : Type) where
  key : Key
  time : Moment
  early : Bool
  payee : Payee P
  gross : Nat
  credit : Nat
  scope : Option Portion
  deriving DecidableEq

structure Voucher (P : Type) where
  ref : Record P
  spans : List Portion
  deriving DecidableEq

variable (face : DebtId → Nat) (v w : Voucher P)

def inside (p q : Portion) := q.lo ≤ p.lo ∧ p.hi ≤ q.hi
def domain (d : DebtId) : Portion := ⟨0,face d⟩
def proper :=
  v.ref.credit ≤ v.ref.gross ∧
  (domain face v.ref.key.1).covered v.spans = v.ref.credit ∧
  ∀ p ∈ v.spans, p.lo < p.hi ∧ inside p (domain face v.ref.key.1) ∧
    inside p (v.ref.scope.getD (domain face v.ref.key.1))

def valid :=
  decide (v.ref.credit ≤ v.ref.gross ∧
    (domain face v.ref.key.1).covered v.spans = v.ref.credit) &&
  v.spans.all fun p => decide (p.lo < p.hi ∧
    (domain face v.ref.key.1).lo ≤ p.lo ∧ p.hi ≤ (domain face v.ref.key.1).hi ∧
    (v.ref.scope.getD (domain face v.ref.key.1)).lo ≤ p.lo ∧
    p.hi ≤ (v.ref.scope.getD (domain face v.ref.key.1)).hi)

theorem valid_exact : valid face v = true ↔ proper face v := by
  simp only [valid,proper,inside,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,and_assoc]

def covers (u : Nat) := ∃ p ∈ v.spans, p.lo ≤ u ∧ u < p.hi

def separate := decide (v.ref.key.1 ≠ w.ref.key.1 ∨ v.ref.key = w.ref.key) ||
  v.spans.all fun p => w.spans.all fun q => decide (p.hi ≤ q.lo ∨ q.hi ≤ p.lo)

theorem separate_exact (a : proper face v) (b : proper face w) :
    separate v w = true ↔
      ∀ u, v.ref.key.1 = w.ref.key.1 → covers v u → covers w u → v.ref.key = w.ref.key := by
  simp only [separate,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ((ne|eq)|disjoint) u d ⟨p,hp,l,r⟩ ⟨q,hq,i,j⟩
    · exact False.elim (ne d)
    · exact eq
    have := disjoint p hp q hq
    omega
  intro single
  by_cases d : v.ref.key.1 = w.ref.key.1
  · by_cases eq : v.ref.key = w.ref.key
    · exact .inl (.inr eq)
    right
    intro p hp q hq
    have lp := (a.2.2 p hp).1
    have lq := (b.2.2 q hq).1
    by_cases h : p.hi ≤ q.lo ∨ q.hi ≤ p.lo
    · exact h
    exact False.elim (eq (single (max p.lo q.lo) d ⟨p,hp,by omega,by omega⟩
      ⟨q,hq,by omega,by omega⟩))
  exact .inl (.inl d)
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
