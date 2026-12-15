import Audit.BookTraceLoanDueResult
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

variable (out : PostedPayments String Party) (c : Contract)

theorem loaded (ok : loadLoan out c = .ok l) :
    l.refusals = [] ∧ l.succession = .none ∧ l.tranches = c.schedule.map Instalment.asTranche := by
  simp only [loadLoan,fromFile,bind,Except.bind,pure,Except.pure] at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok; exact ⟨rfl,rfl,rfl⟩

theorem prepared (d : DemandFacts) (ok : loadLoan out c = .ok l) (active : m.day ≤ day) :
    let x := Replay.record out c m day d l
    Shape x.loan x.date m ∧ ∀ b ∈ x.loan.tranches, b.change = none := by
  obtain ⟨free,succession,bs⟩ := loaded l out c ok
  refine ⟨⟨active,rfl,?_,free,?_⟩,?_⟩
  · intro f mem
    change f ∈ (Normal.clean c).actions.map (precise out) at mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    rfl
  · change (l.succession.atDay l.originalDebtor day).standing = _
    rw [succession]
    rfl
  · intro b mem
    change b ∈ l.tranches at mem
    rw [bs] at mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    rfl

end Due
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
