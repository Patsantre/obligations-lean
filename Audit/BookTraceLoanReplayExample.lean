import Audit.BookTraceLoanReplayScope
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

namespace Example.Activity
set_option maxHeartbeats 4500000

theorem base : reconstructed forms (fun _ => false) sarbash := by
  have good (i : Bool) : passes (packet (if i then 3 else 5)) = true := by
    cases i <;> decide
  have existsFile (i : Bool) : ∃ t : File (forms i) sarbash,
      t.packet = packet (if i then 3 else 5) := by
    have desc := (Desk.read_exact ..).mp (read (if i then 3 else 5))
    obtain ⟨d⟩ := (data_exact _).mpr ⟨⟨desc.2.2⟩,good i⟩
    exact ⟨⟨_,desc,rfl,d⟩,rfl⟩
  apply (from_documents ..).mpr
  intro i j
  obtain ⟨s,a⟩ := existsFile i
  obtain ⟨t,b⟩ := existsFile j
  rw [s.real,t.real,Desk.agrees_exact,a,b]
  exact ⟨fun _ _ _ l r => Option.some.inj (l.symm.trans r),
    fun _ _ _ l r => Option.some.inj (l.symm.trans r)⟩

theorem together :
    Replay.common forms (fun _ => false) id (fun _ => bundle) .byTermAndPayment (fun _ => True) := by
  refine (Replay.common_exact ..).mpr ⟨base,trivial,?_⟩
  intro i
  cases i <;> simp only [id,forms,if_true,Bool.false_eq_true,if_false,Replay.fits,
    Replay.question,Capital.extract,requestList,extractRequest,read,decode_strip] <;> rfl

end Example.Activity

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
