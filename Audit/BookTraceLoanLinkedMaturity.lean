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

namespace Example.LinkedCases
set_option maxHeartbeats 4500000

def onDate := termsAt day10 1 1400 1600
def afterDate := termsAt day10 2 1400 1600

theorem on_date : sample onDate = some (0,0,200,0) := by
  simp only [sample,Linked.question,Linked.brief,Replay.capture,Capital.extract,
    requestList,extractRequest,read1,decode_strip]
  rfl

theorem after_date : sample afterDate = some (0,200,200,0) := by
  simp only [sample,Linked.question,Linked.brief,Replay.capture,Capital.extract,
    requestList,extractRequest,read1,decode_strip]
  rfl

theorem incompatible (c : Contract) (a b n g : Nat)
    (h : sample c = some (a,b,n,g)) (bad : b < n) :
    ¬Linked.common forms1 (fun _ => false) id (fun _ => c) (fun _ => True) := by
  intro ok
  have fit := ((Linked.common_exact ..).mp ok).2.2 ()
  obtain ⟨r,e,l⟩ := (Linked.fits_exact ..).mp fit
  unfold sample at h
  change Capital.extract (forms1 ()) c = .ok r at e
  rw [e] at h
  simp only [Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,bound,firm,_⟩ := h
  have le := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans l (Nat.min_le_left _ _))
  exact Nat.not_le_of_lt bad (firm ▸ bound ▸ le)

theorem no_common : ¬Linked.common forms1 (fun _ => false) id (fun _ => onDate) (fun _ => True) :=
  incompatible onDate 0 0 200 0 on_date (by decide)

end Example.LinkedCases

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
