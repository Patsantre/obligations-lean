import Audit.FormationHolder

/-! Техническая реконструкция. Проверяем приращение прекращения исполнением
на одной отметке, сохраняя один и тот же режим перехода в обоих расчётах. -/
namespace Obligations.Audit.TransferDelta
open ClaimTransfer FormationTransfer
open Surety (Moment)
variable {P : Type} [DecidableEq P]
abbrev Wire (P : Type) := Entry String (Posting String P String)
abbrev Ledger (P : Type) := File String P String

def prior (f : Ledger P) (t : Moment) : Ledger P :=
  {f with payments := f.payments.filter (fun e => e.time.before t)}

def delta (f : Ledger P) (t : Moment) : Option Nat := do
  let a ← ((prior f t).atTime t).toOption
  let b ← (f.atTime t).toOption
  if a.byPerformance ≤ b.byPerformance then some (b.byPerformance - a.byPerformance) else none

def change (f : Ledger P) (t : Moment) (n : Nat) :=
  ∃ a b, (prior f t).atTime t = .ok a ∧ f.atTime t = .ok b ∧
    a.byPerformance + n = b.byPerformance ∧
    b.remaining + n + b.byIdentity = a.remaining + a.byIdentity

theorem delta_iff (f : Ledger P) (t : Moment) (n : Nat) :
    delta f t = some n ↔ change f t n := by
  constructor
  · intro h
    cases ea : (prior f t).atTime t with
    | error e => simp [delta,ea,Except.toOption] at h
    | ok a =>
      cases eb : f.atTime t with
      | error e => simp [delta,ea,eb,Except.toOption] at h
      | ok b =>
        refine ⟨a,b,ea,eb,?_⟩
        have ha : a.remaining + a.discharged = f.claim.quantity := a.balanced
        have hb := b.balanced
        have ia := a.identityWithin
        have ib := b.identityWithin
        simp [delta,ea,eb,Except.toOption,Account.byPerformance] at h
        unfold Account.byPerformance
        omega
  rintro ⟨a,b,ea,eb,h,_⟩
  have le : a.byPerformance ≤ b.byPerformance := by omega
  simp [delta,ea,eb,Except.toOption,le]
  omega

structure Ticket (P : Type) where
  wire : Wire P
  /-- Часть исходного долга по документу. none означает отсутствие погашения. -/
  part : Option Discharge.Extent
  deriving DecidableEq

def units (principal : Nat) : Option Discharge.Extent → Nat
  | none => 0
  | some .whole => principal
  | some (.part p) => p.hi - p.lo

def fits (principal : Nat) : Option Discharge.Extent → Bool
  | none => true
  | some .whole => decide (0 < principal)
  | some (.part p) => decide (p.lo < p.hi ∧ p.hi ≤ principal)

theorem positive (principal : Nat) (p : Option Discharge.Extent) (h : fits principal p = true) :
    units principal p = 0 ↔ p = none := by
  cases p with
  | none => simp [units]
  | some e => cases e <;> simp [units,fits] at * <;> omega

structure Bundle (P : Type) where
  link : Link P
  tickets : List (Ticket P)

def book (l : Link P) (t : Moment) : Option (Ledger P) := do
  let u := l.terms
  let s ← (u.deal.atTime (right l.origin u) u.entries t t u.limits).toOption
  let f ← s.file
  if f.claim.quantity = l.origin.principal ∧ f.claim.id = l.origin.target.duty ∧
     f.opening = l.origin.arose ∧ f.opensBeforeEntries = true ∧ f.payments = u.entries.payments
  then some f else none

end Obligations.Audit.TransferDelta
