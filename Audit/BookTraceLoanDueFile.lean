import Audit.BookTraceLoanDueInput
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

namespace Due
open Surety Surety.Change BookBands Linked
variable (l : Loan String Party) (day : Nat) (m : Moment)

variable (c : Contract) (f : Desk.Form Party Bank)

def make (x : Replay.Record Party) : Option Request :=
  match x.loan.endEvent with
  | .debtorLiquidated cut => some (question x.loan x.date cut x.demand)
  | _ => none

def ask := (Replay.capture c f).bind make

theorem computed (out : PostedPayments String Party) (d : DemandFacts) (o : Report Party)
    (active : m.day ≤ day) (ok : computeReport out c m day d = .ok o) :
    ∃ q, (Replay.fromLoan out c m day d).bind make = some q ∧
      SuretyConsistency.filingModel.admissible q ∧ Net.faithful ⟨q,o.result⟩ := by
  obtain ⟨_,u,_,read,_⟩ := (report_exact ..).mp ok
  have eq := Replay.computed _ _ _ _ _ _ ok
  simp only [Replay.fromLoan,read,Except.toOption,Option.map,Replay.replay] at eq ⊢
  let x := Replay.record out c m day d u
  obtain ⟨h,s⟩ := prepared u day m out c d read active
  have e := evaluated x.loan x.date m x.demand h s o.result eq
  refine ⟨question x.loan x.date m x.demand,rfl,legal ..,?_⟩
  have le := ordered x.loan x.date x.demand _ _
    (ordered_total m x.date x.loan (included x.loan x.date m x.loan.tranches))
  obtain ⟨a,b⟩ := endpoints x.loan x.date m x.demand h.active
  simp only [Net.faithful,e,result,a,b,Nat.add_sub_of_le le,and_self]

theorem from_report (o : Report Party) (ok : extract f c = .ok o) :
    ∃ q, ask c f = some q ∧ SuretyConsistency.filingModel.admissible q ∧
      Net.faithful ⟨q,o.result⟩ := by
  unfold extract at ok
  unfold ask Replay.capture
  cases h : Desk.readForm f with
  | none => rw [h] at ok; contradiction
  | some docs =>
    cases e : decode docs with
    | none => simp [h,e] at ok
    | some p =>
      cases a : processing p with
      | none => simp [h,e,a] at ok
      | some v =>
        simp only [h,e,a] at ok ⊢
        have valid := (compute_exact ..).mp a
        exact computed p.day p.cut c _ _ o valid.2.2.2.2.2.2.2.2.1.ended ok
end Due
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
