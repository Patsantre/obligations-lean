import Audit.BookTraceRegister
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


open Identity Sales.Timed PaymentConsistency PaymentDischargeConsistency
variable {r : Profile} (d : Identity.Case Id Party r) (xs : Lawsuits Id Party)
local notation "H" => BookChronology.pair d.p d.a d.b
local notation "T" => tender H d.other
local notation "N" => net H d.other

theorem discharge_input :
    query d xs (paragraph .perform) = ⟨paragraph .perform,PUnit.unit,T⟩ := by rfl

theorem allocation_input :
    query d xs (paragraph .allocate) = ⟨paragraph .allocate,PUnit.unit,N⟩ := by rfl

theorem clock_ok : (H).knownThrough.before (H).cut = false := by
  simp [BookChronology.pair,Surety.Moment.before]

variable {f : Question → Reply}
theorem discharge_output (h : sound f) :
    f (query d xs (paragraph .perform)) =
      ⟨paragraph .perform,PUnit.unit,some (balance H d.other)⟩ := by
  rw [discharge_input]
  obtain ⟨x,w,eq⟩ := h ⟨paragraph .perform,PUnit.unit,T⟩
    (BookSuretyPayment.admissible H d.other (clock_ok d)).2
  have e := (closing H d.other (clock_ok d) x).mp w
  subst x
  exact eq

theorem allocation_output (h : sound f) :
    f (query d xs (paragraph .allocate)) =
      ⟨paragraph .allocate,PUnit.unit,some (shares H)⟩ := by
  rw [allocation_input]
  obtain ⟨x,w,eq⟩ := h ⟨paragraph .allocate,PUnit.unit,N⟩
    (BookSuretyPayment.admissible H d.other (clock_ok d)).1
  have e := (allocation H d.other (clock_ok d) x).mp w
  subst x
  exact eq

end OriginTrace
end Obligations.Audit.BookFill.Intake
