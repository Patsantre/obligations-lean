import Audit.BookIntakeTicket
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace Desk
open PaymentAllocation BookRevaluation
variable {Bank : Type} [DecidableEq Bank]
set_option maxHeartbeats 600000

variable (t : Ticket Party Bank) (d : Till Party Bank)
def computed :=
  BookCash.before d.file d.cash = .ok d.before ∧
  BookCash.insert d.file d.cash d.before = .ok d.after ∧
  BookCash.journal d.file d.cash d.after = .ok d.days

theorem assemble_exact :
    assemble t = some d ↔ ticketOf d t.index = t ∧
      d.file.wires.rows.get? t.index = some d.transfer ∧ computed d := by
  constructor
  · unfold assemble calculation
    cases row : t.file.wires.rows.get? t.index with
    | none => simp
    | some x =>
      cases a : BookCash.before t.file t.cash with
      | error _ => simp [Except.toOption]
      | ok pre =>
        cases b : BookCash.insert t.file t.cash pre with
        | error _ => simp [Except.toOption,b]
        | ok post =>
          cases c : BookCash.journal t.file t.cash post with
          | error _ => simp [Except.toOption,b,c]
          | ok days =>
            simp only [Except.toOption,Option.bind_eq_bind,Option.bind,b,c]
            intro h
            cases h
            exact ⟨rfl,row,a,b,c⟩
  rintro ⟨h,row,a,b,c⟩
  have eq : assemble (ticketOf d t.index) = some d := by
    simp [assemble,ticketOf,row,calculation,a,b,c,Except.toOption]
  rw [h] at eq
  exact eq

theorem recover (q : BookSanctions.Case String Party) (link : TillLink d q) :
    ∃ t, assemble t = some d := by
  obtain ⟨i,h⟩ := member.mp link.checked.first
  obtain ⟨a,b,c,_⟩ := link.checked.accepted
  exact ⟨ticketOf d i,(assemble_exact _ _).mpr ⟨rfl,h,a,b,c⟩⟩

end Desk
end Obligations.Audit.BookFill.Intake
