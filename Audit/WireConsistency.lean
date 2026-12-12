import Obligations.BankPayment
import Obligations.Consistency

namespace Obligations.Audit.WireConsistency
open Consistency BankPayment PaymentAllocation DesignatedPayment PaymentComponents

inductive Reading where
  | sarbash | plenum54

structure History (s : Sales K P I) (B L : Type) where
  opening : Accounts s
  wire : Wire B L
  address : P → L
  side : Side
  amount : Nat

variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]

/-- Для внутрибанковского перевода на с. 71–73 нет отдельного указания
на момент записи. Внешний none отмечает пробел, внутренний — отсутствие события. -/
def legalDay (w : Wire B L) : Reading → Option (Option Nat)
  | .sarbash => if w.payerBank = w.creditorBank then none else some w.creditedToCreditorBank
  | .plenum54 => some w.performanceDay

theorem betweenBanks_agree (w : Wire B L) (different : w.payerBank ≠ w.creditorBank) :
    legalDay w .sarbash = some w.creditedToCreditorBank ∧
    legalDay w .plenum54 = some w.creditedToCreditorBank := by
  simp [legalDay,Wire.performanceDay,different]

theorem withinBank_readings (w : Wire B L) (same : w.payerBank = w.creditorBank) :
    legalDay w .sarbash = none ∧ legalDay w .plenum54 = some w.creditedToCreditorAccount := by
  simp [legalDay,Wire.performanceDay,same]

inductive Finding (L : Type) where
  | place (p : L)
  | date (d : Option Nat)
  | debts (selected otherDebt : Debt)

inductive Question where
  | place | date | debts

structure Outcome (L : Type) where
  place : L
  day : Option (Option Nat)
  debts : Option (Debt × Debt)

def balances (h : History s B L) (cut : Nat) (d : Option Nat) : Debt × Debt :=
  let opening := h.opening.debt h.side
  let closing := match d with
    | some day => if day ≤ cut then (opening.settle h.amount (h.opening.charges h.side).priority).remaining else opening
    | none => opening
  (closing,h.opening.debt (other h.side))

theorem ledger (h : History s B L) (cut : Nat) :
    ((h.wire.accountsAsOf h.opening (s.contract h.side).id h.amount cut).map
      fun a => (a.debt h.side,a.debt (other h.side))) = .ok (balances h cut h.wire.performanceDay) := by
  have identified : s.lookup (s.contract h.side).id = some h.side := by
    cases h.side
    · exact (lookupContractIds s).1
    · exact (lookupContractIds s).2
  cases hd : h.wire.performanceDay with
  | none => simp [Wire.accountsAsOf,hd,balances,Except.map]
  | some day =>
    by_cases visible : day ≤ cut
    · have posted := designatedResult h.opening _ day h.amount h.side identified
      cases r : h.opening.payById (s.contract h.side).id day h.amount with
      | error e => simp [r,Except.map] at posted
      | ok receipt =>
        simp [r,Except.map] at posted
        simp [Wire.accountsAsOf,hd,visible,r,Except.map,balances,posted]
    · simp [Wire.accountsAsOf,hd,visible,balances,Except.map]

def bank : Model (History s B L) Reading Unit Question (Finding L) (Outcome L) where
  admissible a := a.knownThrough.before a.cut = false
  possible a o := o.place = a.history.wire.creditorOffice ∧
    o.day = legalDay a.history.wire a.reading ∧
    o.debts = o.day.map (balances a.history a.cut.day)
  derives a _ q f :=
    let h := a.history
    match q,f with
    | .place,.place p => p = h.wire.place (s.sale h.side) h.address
    | .date,.date d => legalDay h.wire a.reading = some d
    | .debts,.debts x y => (legalDay h.wire a.reading).isSome = true ∧
        ((h.wire.accountsAsOf h.opening (s.contract h.side).id h.amount a.cut.day).map
          fun b => (b.debt h.side,b.debt (other h.side))) = .ok (x,y)
    | _,_ => False
  satisfies o q f := match q,f with
    | .place,.place p => p = o.place
    | .date,.date d => o.day = some d
    | .debts,.debts x y => o.debts = some (x,y)
    | _,_ => False
  gap a q := match q with
    | .place => False
    | _ => legalDay a.history.wire a.reading = none

theorem bank_realizable : JointlyRealizable (bank (s := s) (B := B) (L := L)) := by
  intro a _
  let h := a.history
  let d := legalDay h.wire a.reading
  refine ⟨⟨h.wire.creditorOffice,d,d.map (balances h a.cut.day)⟩,⟨rfl,rfl,rfl⟩,?_⟩
  intro _ q f claim
  cases q <;> cases f <;> try exact claim
  case debts.debts x y =>
    obtain ⟨known,posted⟩ := claim
    change ((h.wire.accountsAsOf _ _ _ _).map _) = .ok (x,y) at posted
    rw [ledger] at posted
    have same : d = some h.wire.performanceDay := by
      change d.isSome = true at known
      cases r : a.reading with
      | plenum54 => simp [d,r,legalDay]
      | sarbash =>
        by_cases sameBank : h.wire.payerBank = h.wire.creditorBank <;>
          simp_all [d,r,legalDay,Wire.performanceDay]
    change d.map _ = some (x,y)
    rw [same]
    exact congrArg some (Except.ok.inj posted)

theorem bank_compatible : Compatible (bank (s := s) (B := B) (L := L)) :=
  joint_implies_compatible _ bank_realizable

end Obligations.Audit.WireConsistency
