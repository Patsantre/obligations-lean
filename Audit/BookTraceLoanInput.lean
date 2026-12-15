import Audit.BookTraceMarkTime
import Obligations.SuretyLifecycle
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

structure Instalment where
  number : Nat
  face : Nat
  maturity : Surety.Change.Maturity

def Instalment.asTranche (t : Instalment) : Tranche :=
  ⟨t.number,⟨t.face,0,t.maturity⟩,none,none,0⟩

structure Entry where
  number : Nat
  mark : Mark
  deriving DecidableEq

structure Contract where
  opened : Date
  signed : Date
  duration : Duration
  schedule : List Instalment
  allocation : Nat → List (Nat × Nat)
  actions : List Entry

def Contract.validParts (c : Contract) :=
  c.actions.all fun x => decide (x.mark.part.first ≤ x.mark.part.past) &&
    c.schedule.any fun t => decide (t.number = x.number ∧ x.mark.part.past ≤ t.face)

theorem parts_exact (c : Contract) :
    c.validParts = true ↔ ∀ x ∈ c.actions, x.mark.part.first ≤ x.mark.part.past ∧
      ∃ t ∈ c.schedule, t.number = x.number ∧ x.mark.part.past ≤ t.face := by
  simp only [Contract.validParts,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]

variable (out : PostedPayments String Party) (c : Contract) (cut : Moment) (day : Nat)

def precise (x : Entry) : Submission String Party :=
  let t := out.file.terms
  ⟨out.file.loan.id,t.id,t.creditor,t.surety,x.number,.principal,x.mark.part,
    x.mark.time.day,.ordinary x.mark.route,some x.mark.time.withinDay⟩

def summary (x : Entry) : Surety.Filing String Party :=
  let s := precise out x
  ⟨s.debt,s.undertaking,s.claimant,s.respondent,x.mark.time,x.mark.route,s.portion.past - s.portion.first⟩

def loadLoan := fromFile out.file c.opened c.signed (c.schedule.map Instalment.asTranche) c.allocation

def prepare (l : Loan String Party) : Loan String Party :=
  {l with duration := c.duration, endEvent := .debtorLiquidated cut, filings := c.actions.map (precise out)}

theorem journal_kept (l : Loan String Party) :
    (prepare out c cut l).ledger = l.ledger ∧ (prepare out c cut l).tranches = l.tranches ∧
    (prepare out c cut l).calendar = l.calendar ∧ (prepare out c cut l).terms = l.terms :=
  ⟨rfl,rfl,rfl,rfl⟩

def periods (l : Loan String Party) :=
  l.tranches.map fun t => (t.number,t.windowAt l.calendar l.signed c.duration (min day cut.day))

inductive Error where
  | documents | malformed | assessment (why : Problem) | nonmonetary
  deriving DecidableEq

def readOutcome (o : Outcome Party) : Except Error Protected :=
  match o.onSurety with
  | none => .ok ⟨0,o.unresolved⟩
  | some claim =>
    match claim.content with
    | .perform n => .ok ⟨n,o.unresolved⟩
    | .refrain _ => .error .nonmonetary

def timely (limits : List (Nat × Window)) (x : Entry) :=
  limits.any fun w => decide (w.1 = x.number ∧ x.mark.time.day ≤ w.2.last)

theorem timely_exact (l : Loan String Party) (x : Entry) :
    timely (periods c cut day l) x = true ↔ ∃ t ∈ l.tranches,
      t.number = x.number ∧ x.mark.time.day ≤
        (t.windowAt l.calendar l.signed c.duration (min day cut.day)).last := by
  simp only [timely,periods,List.any_eq_true,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨t,mem,rfl⟩,h⟩
    exact ⟨t,mem,h⟩
  rintro ⟨t,mem,h⟩
  exact ⟨_,⟨t,mem,rfl⟩,h⟩

def filtered (l : Loan String Party) :=
  (c.actions.filter (timely (periods c cut day l))).map (summary out)

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
