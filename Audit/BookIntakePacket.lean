import Audit.BookIntakeFinal
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


open Origin Versions

structure PacketData (Party Bank Evidence : Type) (DeskData : Type 1) [DecidableEq Party] [DecidableEq Bank] where
  p : ConsecutivePayments String Party
  q : BookSanctions.Case String Party
  terms : Terms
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
  bank : Evidence
  difference : Option Int
  price : BookDeposit.Ledger Party
  side : Bool
  damage : Nat
  path : Route Party
  attempt : BookCash.Attempt String Party
  second : BookDeposit.Ledger Party
  group : GroupFile second
  job : WorkCase Party
  exchange : ExchangeCase group
  till : DeskData
  fin : Finale Party

abbrev Packet (Party Bank : Type) [DecidableEq Party] [DecidableEq Bank] :=
  PacketData Party Bank (BankSource Party) (Till Party Bank)

def PacketData.replaceBank {Bank Evidence New : Type} [DecidableEq Bank]
    (z : PacketData Party Bank Evidence (Till Party Bank)) (b : New) : PacketData Party Bank New (Till Party Bank) :=
  ⟨z.p,z.q,z.terms,z.other,z.contract,z.cut,z.day,z.wish,z.comparison,z.actor,z.facts,z.closed,
    z.hearing,z.cash,z.onDay,z.transfer,z.deal,b,z.difference,z.price,z.side,z.damage,z.path,
    z.attempt,z.second,z.group,z.job,z.exchange,z.till,z.fin⟩

def PacketData.replaceTill {Bank Evidence : Type} {Before After : Type 1} [DecidableEq Bank]
    (z : PacketData Party Bank Evidence Before) (d : After) : PacketData Party Bank Evidence After :=
  ⟨z.p,z.q,z.terms,z.other,z.contract,z.cut,z.day,z.wish,z.comparison,z.actor,z.facts,z.closed,
    z.hearing,z.cash,z.onDay,z.transfer,z.deal,z.bank,z.difference,z.price,z.side,z.damage,z.path,
    z.attempt,z.second,z.group,z.job,z.exchange,d,z.fin⟩

variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)

structure LocalChecks : Prop where
  till : TillLink z.till z.q

def processing := compute z.p z.q z.terms z.hearing z.cut z.day z.cash z.onDay z.transfer z.deal
def routeOK := ∃ path, raw path = z.path ∧ PathOK path
def otherChecks := BookSanctions.valid z.q ∧ actorOK z.q z.actor ∧ faultOK z.q z.facts z.closed ∧
  connected z.q z.actor z.facts z.closed ∧ z.terms.clause = .prohibited ∧ linkedPrice z.bank.ledger z.price ∧
  AttemptOK z.price z.attempt ∧ routeOK z ∧ WorkOK z.job ∧ FinalOK z.fin z.q.reading

def otherTest := courtTest z.q && linkTest z.q z.actor z.facts z.closed &&
  decide (z.terms.clause = .prohibited) && priceCheck z.bank.ledger z.price &&
  attemptCheck z.price z.attempt && (route z.path).isSome && workTest z.job && finalTest z.fin z.q.reading

theorem other_exact : otherTest z = true ↔ otherChecks z := by
  simp only [otherTest,otherChecks,Bool.and_eq_true,court_exact,link_exact,decide_eq_true_iff,price_exact,attempt_exact,
    and_assoc,final_exact,work_exact,routeOK,← route_exact]
  cases route z.path <;> simp

def verified (v : Result String Party) :=
  valid z.p z.q z.terms z.hearing z.cut z.day z.cash z.onDay z.transfer z.deal v ∧ otherChecks z
def within := bankOK (bankData z.bank) z.difference
def passes := (processing z).isSome && otherTest z && within z

theorem passes_exact : passes z = true ↔ ∃ v, verified z v ∧ within z = true := by
  simp only [passes,Bool.and_eq_true,processing,verified,← compute_exact,other_exact]
  cases compute z.p z.q z.terms z.hearing z.cut z.day z.cash z.onDay z.transfer z.deal <;> simp [and_assoc]

end Obligations.Audit.BookFill.Intake
