import Audit.BookTraceLoanCapacity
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

variable (l : Loan String Party) (b : Tranche)
local notation "value" => fun f => portion l day m b f false
local notation "lines" => line l day m b
local notation "short" => summaryOf out m day

def reduction (f : Submission String Party) :=
  match lines f with
  | [s] => (value) f - room out m s
  | _ => (value) f

def loss := cost (reduction out m day l b) l.filings
def gross := cost (value) l.filings
def excess := gross m day l b - upper (detailedPart l day m b)

theorem one_loss (f : Submission String Party) :
    available (short (lines f)) + reduction out m day l b f = (value) f := by
  have empty : available (short []) = 0 := rfl
  unfold reduction line
  split
  · simp [empty]
  split
  · simp only [single_available]
    exact (show ∀ x y : Nat, min x y + (x-y) = x by intro x y; omega) _ _
  · simp [empty]

theorem accounting : available (short (tranche l day m b)) + loss out m day l b = gross m day l b := by
  unfold loss gross tranche
  rw [available_bind]
  generalize l.filings = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [cost]
    have h := one_loss out m day l b x
    simp only at h ih ⊢
    omega

theorem enough_iff (active : m.day ≤ day) :
    upper (detailedPart l day m b) ≤ available (short (tranche l day m b)) ↔
      loss out m day l b ≤ excess m day l b := by
  have h := accounting out m day l b
  have e : upper (detailedPart l day m b) ≤ gross m day l b := high l day m b active
  unfold excess
  omega

end Linked

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
