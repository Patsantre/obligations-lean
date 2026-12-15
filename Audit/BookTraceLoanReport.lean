import Audit.BookTraceLoanInput
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

structure Paid where
  number : Option Nat
  debt : String
  day : Nat
  part : Surety.Component
  amount : Nat
  under : Option String
  deriving DecidableEq

def posting (x : Posting String) : Paid :=
  ⟨x.number,x.receipt.debt,x.receipt.day,x.receipt.part,x.receipt.amount,x.receipt.under⟩

theorem posting_inj (x y : Posting String) (eq : posting x = posting y) : x = y := by
  rcases x with ⟨_,⟨_,_,_,_,_⟩⟩
  rcases y with ⟨_,⟨_,_,_,_,_⟩⟩
  simp only [posting,Paid.mk.injEq] at eq
  rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  rfl

structure Facts where
  openings : Nat × Nat
  schedule : List (Nat × Nat × Option Nat)
  ledger : List Paid
  limits : List (Nat × Window)
  cap : Option Nat
  deriving DecidableEq

def paidBefore (l : Loan String Party) (x : Entry) :=
  l.ledger.foldl (fun n p =>
    if p.number = some x.number ∧ p.receipt.debt = l.key ∧ p.receipt.part = .principal ∧
        p.receipt.day < x.mark.time.day then n + p.receipt.amount else n) 0

def residual (b : Band) (paid : Nat) := b.past - max b.first paid

theorem residual_bounds (b : Band) (paid : Nat) :
    residual b paid ≤ b.past - b.first ∧
    (residual b paid = 0 ↔ b.past ≤ b.first ∨ b.past ≤ paid) ∧
    (paid ≤ b.first → residual b paid = b.past - b.first) := by
  unfold residual
  omega

def netSummary (out : PostedPayments String Party) (l : Loan String Party) (x : Entry) :=
  {summary out x with principalClaimed := residual x.mark.part (paidBefore l x)}

def netFilings (out : PostedPayments String Party) (c : Contract) (cut : Moment) (day : Nat)
    (l : Loan String Party) :=
  (c.actions.filter (timely (periods c cut day l))).map (netSummary out l)

theorem net_member (out : PostedPayments String Party) (c : Contract) (cut : Moment) (day : Nat)
    (l : Loan String Party) (f : Surety.Filing String Party) :
    f ∈ netFilings out c cut day l ↔ ∃ x ∈ c.actions,
      (∃ t ∈ l.tranches, t.number = x.number ∧
        x.mark.time.day ≤ (t.windowAt l.calendar l.signed c.duration (min day cut.day)).last) ∧
      netSummary out l x = f := by
  simp only [netFilings,List.mem_map,List.mem_filter,timely_exact,and_assoc]

structure Report (P : Type) where
  evidence : Facts
  filings : Lawsuits String P
  inTime : Lawsuits String P
  net : Lawsuits String P
  result : Protected

variable (out : PostedPayments String Party) (c : Contract) (cut : Moment) (day : Nat)
  (d : Surety.DemandFacts)

def details (l : Loan String Party) : Facts :=
  ⟨(l.opened.serial,l.signed.serial),l.tranches.map (fun t => (t.number,t.initial.principal,t.initial.maturity.last)),
    l.ledger.map posting,periods c cut day l,l.terms.totalPaymentLimit⟩

def computeReport : Except Error (Report Party) := do
  if !c.validParts then throw .malformed
  let l ← (loadLoan out c).mapError Error.assessment
  let o ← ((prepare out c cut l).claims day d).mapError Error.assessment
  let result ← readOutcome o
  return ⟨details c cut day l,c.actions.map (summary out),filtered out c cut day l,netFilings out c cut day l,result⟩

def obtained (r : Report Party) :=
  c.validParts = true ∧ ∃ l o,
    loadLoan out c = .ok l ∧ (prepare out c cut l).claims day d = .ok o ∧
    readOutcome o = .ok r.result ∧ r.evidence = details c cut day l ∧
    r.filings = c.actions.map (summary out) ∧ r.inTime = filtered out c cut day l ∧
    r.net = netFilings out c cut day l

theorem report_exact (r : Report Party) :
    computeReport out c cut day d = .ok r ↔ obtained out c cut day d r := by
  unfold computeReport obtained
  cases h : c.validParts <;> simp [h,bind,Except.bind,throw,Except.error,pure,Except.pure,Except.mapError]
  cases loadLoan out c with
  | error err => simp
  | ok l =>
    simp
    cases (prepare out c cut l).claims day d with
    | error err => simp
    | ok o =>
      simp
      cases readOutcome o with
      | error err => simp
      | ok x =>
        cases r
        simp [and_comm,and_left_comm,and_assoc,eq_comm]

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
