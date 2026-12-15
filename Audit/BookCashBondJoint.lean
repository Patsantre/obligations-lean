import Audit.BookCashBacking

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {P I B L Q R : Type} {s : Sales String P I} [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D String P)
variable (ev : List (Attribution String P)) (qs : List (Observation P)) (ds : List Demand)
open ClaimTransfer
open ClaimTransfer.Formality
variable (c : Sale String P)
open ClaimTransfer.Priority
variable (x : Contest String P)
variable (e : Receipt String P)
open DebtAssumption
open AssignedSetoff (Reading)
variable (out : Totals) (u : Shift String P)
variable (choice : Option Nat) (breach : Bool) (effect : Effect) (risk : Risk String P)
variable (m : Offset P) (mode : AssignedSetoff.Reading) (o : AssignedSetoff.Result P)
variable (b : Running String P o.holderRemaining) (v : Decision) (h : Estate String P)

variable (y : Proposal P)

variable (k : Bond P)

private def checkDuty (q : Except DebtAssumption.Problem (Option (Obligation P Nat)))
    (expected : Option (Obligation P Nat)) : Bool :=
  match q,expected with
  | .ok none,none => true
  | .ok (some a),some b =>
    decide (a.debtor = b.debtor ∧ a.creditor = b.creditor ∧ a.content = b.content)
  | _,_ => false

private theorem check_exact_duty (q : Except DebtAssumption.Problem (Option (Obligation P Nat)))
    (expected : Option (Obligation P Nat)) :
    checkDuty q expected = true ↔ q = .ok expected := by
  cases q with
  | error => simp [checkDuty]
  | ok t =>
    cases t with
    | none => cases expected <;> simp [checkDuty]
    | some a =>
      cases expected with
      | none => simp [checkDuty]
      | some b => cases a; cases b; simp [checkDuty]

def pastDue : Bool :=
  let base := {(shiftedFile g p a r c u y).debt.exercise with pleadedOn := none}
  u.cut.day > 0 && base.onDay u.cut.day == .enforceable &&
    base.onDay (u.cut.day - 1) == .enforceable

def relevant (status : Support) : Bool :=
  status == .incoming || status == .awaitingSurety || status == .ended

def inspectBond : Option (Support × Nat) := do
  let cover ← (protection g p a r c u y k).toOption
  let n ← (assessBond p r c u y k cover.principal).toOption
  if pastDue g p a r c u y && relevant cover.status && cover.provider == k.provider &&
      cover.principal == supportedAmount y cover.status &&
      checkDuty (lawsuit g p a r c u y k) (Money.paymentDuty k.provider c.buyer id n) then
    some (cover.status,n)
  else none

def bondLaw (status : Support) (n : Nat) :=
  pastDue g p a r c u y = true ∧ relevant status = true ∧
  protection g p a r c u y k = .ok ⟨status,k.provider,supportedAmount y status⟩ ∧
  lawsuit g p a r c u y k = .ok (Money.paymentDuty k.provider c.buyer id n) ∧
  backingWitness p c u y status ∧ bondWitness p r c u y k (supportedAmount y status) n ∧
  n ≤ y.state.account.remaining ∧ (status ≠ .incoming → n = 0)

private theorem extract {α β E : Type} {q : Except E α} {f : α → Option β} {v : β}
    (read : (q.toOption >>= f) = some v) : ∃ t, q = .ok t ∧ f t = some v := by
  cases q with
  | error => contradiction
  | ok t => exact ⟨t,rfl,read⟩

theorem inspect_exact (yes : solution g p a z days r ev qs ds c x e u choice m mode h y) (status : Support) (n : Nat) :
    inspectBond g p a r c u y k = some (status,n) ↔ bondLaw g p a r c u y k status n := by
  have clock : u.known.before u.cut = false := yes.2.2.2.1.2.2.1
  unfold inspectBond
  constructor
  · intro test
    obtain ⟨⟨st,provider,amount⟩,cov,more⟩ := extract test
    obtain ⟨value,assessed,finish⟩ := extract more
    split at finish
    · rename_i passed
      simp only [Option.some.injEq,Prod.mk.injEq] at finish
      obtain ⟨rfl,rfl⟩ := finish
      simp only [Bool.and_eq_true,beq_iff_eq,check_exact_duty] at passed
      obtain ⟨⟨⟨⟨due,active⟩,rfl⟩,rfl⟩,claim⟩ := passed
      have proof := (bond_exact p r c u y k _ _ clock).mp assessed
      refine ⟨due,active,cov,claim,backing_read g p a z days r ev qs ds c x e u choice m mode h y yes _,proof,?_⟩
      obtain ⟨_,_,_,_,_,_,le,_⟩ := proof
      change value ≤ supportedAmount y st at le
      by_cases active : st = .incoming
      · simp [supportedAmount,active] at le
        exact ⟨le,fun h => False.elim (h active)⟩
      · simp [supportedAmount,active] at le
        simp [le]
    · contradiction
  · rintro ⟨due,active,cov,claim,_,proof,_⟩
    have read := (bond_exact p r c u y k _ _ clock).mpr proof
    rw [cov]
    simp only [Except.toOption,bind,Option.bind]
    rw [read]
    simp [Except.toOption,due,active,check_exact_duty,claim]

end Obligations.Audit.BookCash
