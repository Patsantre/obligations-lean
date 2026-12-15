import Audit.BookTraceLoanLinkedTotal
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

namespace Linked
open BookBands Security Surety
variable (out : PostedPayments String Party) (m : Moment) (day : Nat)

def previousDue (d : Nat) :=
  let loan := postedInstallments out.file.loan out.file.journal
  if d = 0 then 0 else (loanPosition loan out.file.status out.file.calendar (d - 1)).due

def rejected (s : Filing String Party) :=
  let t := out.file.terms
  let loan := postedInstallments out.file.loan out.file.journal
  s.debt != loan.id || s.undertaking != t.id || s.claimant != t.creditor ||
    s.respondent != t.surety || s.route = .informalDemand || m.before s.atTime ||
    s.atTime.day < t.effectiveFrom || !t.activeOn s.atTime.day

def room (s : Filing String Party) :=
  if rejected out m s then 0 else previousDue out s.atTime.day

theorem single_available (s : Filing String Party) :
    available (summaryOf out m day [s]) = min s.principalClaimed (room out m s) := by
  have h := (summary_ok out m day [s]).1
  unfold scan at h
  rw [List.forIn_cons] at h
  unfold BookChronology.step at h
  dsimp only at h
  unfold room rejected previousDue
  dsimp only
  split at h
  · rename_i e
    have eq : (Except.ok (MProd.mk 0 (MProd.mk 0 0)) : Except EndIssue State) =
        .ok (summaryOf out m day [s]) := h
    rw [← Except.ok.inj eq,if_pos e]
    simp [available]
  rename_i e
  rw [if_neg e]
  split at h <;> simp only [bind,Except.bind] at h <;> simp [pure,Except.pure] at h <;>
    rw [← h] <;> simp [available] <;> split <;> simp

theorem available_bind {α : Type} (lines : α → Lawsuits String Party) (xs : List α) :
    available (summaryOf out m day (xs.bind lines)) =
      cost (fun x => available (summaryOf out m day (lines x))) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change available (summaryOf out m day (lines x ++ xs.bind lines)) = _
    rw [summary_join,cost,← ih]
    simp only [available,merge]
    omega
end Linked

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
