import Audit.BookOrderLiteral
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Rival
open ClaimTransfer.Priority

structure Case (P : Type) [DecidableEq P] where
  payment : ConsecutivePayments String P
  split : Distribution
  deal : Resale String P
  day : Nat
  cut : Moment
  facts : DealFacts String P

structure Report (P : Type) where
  risk : Risk String P
  left : Nat
  discharged : Nat
  received : Nat
  deriving DecidableEq

variable (c : Case P) (v : BookFill.Review P)
def race := portionRace c.payment c.split c.deal c.day c.cut c.facts v.receipt v.firstPrice v.rivalPrice
def primary : Grant String P :=
  ⟨c.deal.deal,c.deal.buyer,c.deal.effective,(assignedValue c.split c.deal).holderLeft⟩
def secondary : Grant String P :=
  ⟨c.facts.rival,c.facts.third.purchaser,c.facts.third.acquired,0⟩
def expectedOrder : ClaimTransfer.Priority.Order String P :=
  ⟨some (primary c),[secondary c]⟩

def bookRisk := riskValue c.payment c.split c.deal c.cut c.facts
def exposure := (race c v).riskAt v.receipt c.facts.knowledge c.cut c.cut c.cut
def position := (race c v).positionAt c.cut c.cut v.findings

abbrev AccountAt (P : Type) := ClaimTransfer.Bargain.Position String P Unit
def agrees (r : Risk String P) (x : AccountAt P) :=
  r.earlier = primary c ∧ r.paidTo = c.facts.third.purchaser ∧
  r.amountPaid = c.facts.toRival ∧ r.paidTo ≠ r.earlier.recipient ∧
  x.right = c.payment.opening.loan.id ∧ x.debtor = c.payment.opening.loan.debtor ∧
  x.holder = some r.earlier.recipient ∧ x.original = 0 ∧ x.elsewhere = 0 ∧
  x.assigned + x.discharged = r.earlier.units ∧
  x.actuallyReceived ≤ x.discharged

def verify (r : Risk String P) (x : AccountAt P) :=
  @decide (agrees c r x) (by unfold agrees; infer_instance)

def project (r : Risk String P) (x : AccountAt P) : Report P :=
  ⟨r,x.assigned,x.discharged,x.actuallyReceived⟩

def assess : Except Problem (Option (Report P)) := do
  let ord ← (race c v).atTime c.facts.paidOn c.cut
  let some r ← exposure c v | return none
  let some b ← bookRisk c | return none
  let some x ← position c v | return none
  if ord = expectedOrder c ∧ r = b ∧ verify c r x = true then return some (project r x)
  return none

def reconciled (out : Report P) :=
  (race c v).atTime c.facts.paidOn c.cut = .ok (expectedOrder c) ∧
  exposure c v = .ok (some out.risk) ∧ bookRisk c = .ok (some out.risk) ∧
  ∃ x, position c v = .ok (some x) ∧ agrees c out.risk x ∧ project out.risk x = out
end Rival
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
