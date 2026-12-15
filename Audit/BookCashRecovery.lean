import Audit.BookCashBondSolver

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

variable (j : Attempt String P) (early : Refusal)
variable (status : Support) (n : Nat)
variable (last : StatutoryDebt.Balance P Nat)

def dischargedByBond :=
  Surety.received ((securityRows p u y k).drop 1) u.cut.day
    (fun t => t.debt = contractId p && t.under = some k.id)

def netCredits := creditedAfter (afterOffset y.totals y.posting) y.state
def byHeir := y.state.account.remaining - last.afterPayments

/-- Отдельная реконструкция. Внешние выплаты исчерпывают лимит, но
не относятся к этой части капитала. Возвратов поручителю пока не было. -/
def recoveryFile : Surety.RecoveryFile String P :=
  let loan := {securedLedger p c u y with payments :=
    [⟨u.cut.day,netCredits y - dischargedByBond p u y k⟩,⟨h.cut.day,byHeir y last⟩]}
  {terms := {undertaking p r c k with debtor := u.incoming},loan,
   journal := ((securityRows p u y k).drop 1)}

def dualBalance : Surety.Balances :=
  ⟨last.afterPayments,dischargedByBond p u y k⟩

def historyClosed :=
  estateBalance g p a r c (afterOffset y.totals y.posting) u y.state h = .ok last ∧
  dischargedByBond p u y k ≤ netCredits y ∧
  (recoveryFile p r c u h y k last).balances h.cut.day = .ok (dualBalance p u y k last)

def liquidation (amount : Nat) : Assessment SuretyConsistency.ProceedsHistory Surety.Priority :=
  ⟨⟨dualBalance p u y k last,amount,h.cut.day⟩,h.cut,h.known,.originalFirst⟩

def allocationLaw (amount : Nat) (d : Surety.Distribution) :=
  Witness SuretyConsistency.proceedsModel (liquidation p u h y k last amount) (some d) ∧
  d.toCreditor + d.toSurety + d.surplus = amount ∧
  d.toCreditor + d.remaining.originalCreditor = last.afterPayments ∧
  d.toSurety + d.remaining.surety = dischargedByBond p u y k ∧
  (0 < d.toSurety → d.remaining.originalCreditor = 0) ∧
  soldBalance g p days + y.totals.discharged + y.posting.applied +
    (netCredits y - dischargedByBond p u y k) + byHeir y last +
    d.toCreditor + d.toSurety + d.remaining.originalCreditor + d.remaining.surety =
      (a.debts p.tender.contract).principal

theorem distribute_all (yes : securedSolution g p a z days r ev qs ds c x e u choice m mode h y k j early status n)
    (closed : historyClosed g p a r c u h y k last) (amount : Nat) :
    ∃ d, (dualBalance p u y k last).distribute amount = .ok d ∧
      allocationLaw g p a days u h y k last amount d := by
  let q := liquidation p u h y k last amount
  have clock : h.known.before h.cut = false := yes.1.1.2.2.2.2.2.2.1.1.2.2.1
  obtain ⟨d,run,first⟩ := SuretyConsistency.original_first_pays q.history
  obtain ⟨v,w⟩ := SuretyConsistency.proceeds_realizable q ⟨clock,Nat.le_refl _⟩
  have eq : v = some d := w.2 () () (.posted d) run
  subst v
  obtain ⟨cash,senior,junior⟩ := Surety.distributionConserves _ _ _ _ run
  refine ⟨d,run,w,cash,senior,junior,first,?_⟩
  change d.toCreditor + d.remaining.originalCreditor = last.afterPayments at senior
  change d.toSurety + d.remaining.surety = dischargedByBond p u y k at junior
  have paid := closed.2.1
  have kept := (yes.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2 last closed.1).2.2
  change soldBalance g p days + y.totals.discharged + y.posting.applied +
    netCredits y + byHeir y last + last.afterPayments = (a.debts p.tender.contract).principal at kept
  omega

theorem proceeds_registered : Paragraphs.Specializes SuretyConsistency.proceedsModel
    (Paragraphs.entry ⟨.security,9⟩).statement := .direct

end Obligations.Audit.BookCash
