import Audit.BookOrderFormExact
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace Common
open Timeline Timeline.Slices Timeline.Slices.Vouchers

structure Request (Party Bank : Type) [DecidableEq Party] [DecidableEq Bank] where
  debt : Debt String
  paid : Nat
  court : CourtId Party
  bank : BankId Party
  candidate : Party
  award : IndependentGuarantee.GuarantorLiability.Award String Party
  terms : BookReadings.Terms
  other : Nat
  contract : BookPayments.Contract
  cut : Moment
  day : Nat
  wish : Option Nat
  comparison : Nat
  actor : PerformerConsistency.History String Party
  facts : Moment → Responsibility.Facts String
  closed : Option Moment
  hearing : Surety.Hearing String Party
  cash : Nat
  onDay : Nat
  transfer : Resale String Party
  deal : DealFacts String Party
  difference : Option Int
  price : BookDeposit.Ledger Party
  side : Bool
  damage : Nat
  path : Intake.Route Party
  attempt : BookCash.Attempt String Party
  second : BookDeposit.Ledger Party
  group : GroupFile second
  job : WorkCase Party
  exchange : ExchangeCase group
  till : Intake.Desk.Ticket Party Bank
  fin : Finale Party

variable (ar : Archive P) (r : Request P B) (early : Early) (x : Loaded P B)

def attach (p : ConsecutivePayments String P) (q : BookSanctions.Case String P)
    (b : BankEntry P) : Intake.Desk.Form P B :=
  ⟨p,q,r.terms,r.other,r.contract,r.cut,r.day,r.wish,r.comparison,r.actor,r.facts,r.closed,
    r.hearing,r.cash,r.onDay,r.transfer,r.deal,⟨b.ledger,r.candidate,b.rates,r.award,b.loss,b.established⟩,
    r.difference,r.price,r.side,r.damage,r.path,r.attempt,r.second,r.group,r.job,r.exchange,r.till,r.fin⟩

def expand :=
  (payment ar.journal r.debt r.paid).bind fun p =>
  (courtAt ar r.court).bind fun q =>
  (Events.bankAt ar r.bank).bind fun b => some (attach r p q b)

def lookup (form : Intake.Desk.Form P B) :=
  ∃ p q b, payment ar.journal r.debt r.paid = some p ∧ courtAt ar r.court = some q ∧
    Events.bankAt ar r.bank = some b ∧ attach r p q b = form

theorem expand_exact (form : Intake.Desk.Form P B) :
    expand ar r = some form ↔ lookup ar r form := by
  simp only [expand,Option.bind_eq_some,Option.some.injEq,lookup]
  exact ⟨fun ⟨p,a,q,c,b,d,e⟩ => ⟨p,q,b,a,c,d,e⟩,fun ⟨p,q,b,a,c,d,e⟩ => ⟨p,a,q,c,b,d,e⟩⟩

end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
