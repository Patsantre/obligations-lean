import Audit.BookRevaluationWindow
import Audit.BookUseJoint

namespace Obligations.Audit.BookRevaluation
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookWires BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  [DecidableEq P]
open BookSanctions

structure Dossier (s : Sales K P I) (B L : Type) where
  wires : Book s B L
  profile : Profile
  fx : Side → Clause
  contract : BookPayments.Contract
  horizon : Horizon
  episode : K
  interest : Interest K P
  sanction : BookSanctions.Terms K P
  limit : BookLoss.Limit K
  conduct : CreditorFaultConsistency.History K P
  original : FullDamagesConsistency.History K P
  previous : Accounts s
  useTerms : WireTransferParagraphs.UseTerms
  first : Row

variable (g : Dossier s B L) (days : Series)

def docket : BookSanctions.Case K P :=
  let v := BookSanctions.context g.contract g.horizon ⟨0,0⟩ (principal g.wires.opening.debt)
    [] (key g.wires) g.episode g.interest g.profile g.sanction
  let a := BookSanctions.account v
  let adj := {a with incident := {a.incident with
    breachOn := base (s := s) ⟨0,0⟩ days g.interest.side}}
  {v with interest := {v.interest with history := {v.interest.history with account := adj}}}

def calendar := window g.wires g.profile g.fx g.horizon.cut.day

def conditions :=
  let q := docket g days
  BookWires.inScope g.wires g.contract g.horizon g.profile g.interest ∧
  BookUse.ready g.wires g.horizon g.previous g.useTerms g.first ∧
  marked g.profile g.fx (opening g.wires g.fx) g.first.day ∧
  BookSanctions.valid q ∧ BookLoss.ready q g.limit ∧ BookLoss.linked q g.conduct ∧
  (BookLoss.baseline q).history.creditorConduct = [g.conduct.review] ∧
  g.original.file = BookLoss.beforeReview q ∧
  (FullDamagesConsistency.model K P (K × Nat)).admissible
    ⟨g.original,g.horizon.cut,g.horizon.known,()⟩

def inputs := calendar g = .ok days ∧ conditions g days

structure Answer (K P : Type) where
  claims : Damages.DefaultInterest.Claims K P
  sanctions : BookSanctions.Result
  limit : Damages.ClauseStatus K × (Nat → Nat)
  initialLoss : Damages.Loss
  usePayment : UseInterestConsistency.Balances

inductive Rule where
  | bank | interest | sanction | loss | limit | usePayment

def rule (x : Answer K P) : Rule → Prop
  | .bank => coherent g.wires g.profile g.fx g.contract g.episode g.horizon.cut.day days
  | .interest => Witness (DefaultInterestConsistency.model K P) (docket g days).interest x.claims
  | .sanction =>
    let q := docket g days
    Witness (BookSanctions.model q) (atDate q) x.sanctions ∧
      BookSanctions.reconciled q x.claims x.sanctions ∧
      (tariff q).incident.breachOn = base (s := s) ⟨0,0⟩ days g.interest.side
  | .loss =>
    let q := docket g days
    Witness (FullDamagesConsistency.model K P (K × Nat))
      ⟨g.original,g.horizon.cut,g.horizon.known,()⟩
      (x.initialLoss,g.conduct.net - (payments q).damages) ∧
    Witness (CreditorFaultConsistency.model K P)
      ⟨g.conduct,g.horizon.cut,g.horizon.known,()⟩ (BookLoss.finding q g.conduct) ∧
    x.initialLoss.net = g.conduct.net ∧
    q.interest.history.loss = LossReview.reduce x.initialLoss (BookLoss.finding q g.conduct).2 ∧
    q.interest.history.loss.net = g.conduct.order.remaining ∧
    Witness BookLoss.full (BookLoss.baseline q) (BookLoss.position q)
  | .limit =>
    let q := docket g days
    Witness (LiabilityCapConsistency.model K P) (BookLoss.assessment q g.limit) x.limit ∧
      BookLoss.consistent q g.limit x.sanctions.choice x.limit.2
  | .usePayment =>
    Witness UseInterestConsistency.period (BookUse.input g.horizon g.previous g.useTerms g.first)
      (.ok x.usePayment) ∧ x.usePayment.original = g.wires.opening.debt g.first.side ∧
    x.usePayment.remaining = update g.wires g.wires.opening.debt g.first g.first.side ∧
    ∃ z, book g.wires g.profile g.fx (opening g.wires g.fx) g.first = .ok z ∧
      z.debts g.first.side = x.usePayment.remaining

end Obligations.Audit.BookRevaluation
