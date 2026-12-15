import Audit.BookTraceLoanAllocatedCheck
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

namespace Example.Shifted
set_option maxHeartbeats 4500000
def observationAt (c : Contract) :=
  (Allocated.read (docs ()) c .afterLast).map fun x =>
    (minimum x.query,maximum x.query,x.result.confirmed,x.result.undecided)

theorem base : reconstructed docs (fun _ => false) sarbash := by
  have passed : passes shifted = true := by decide
  have desc := (Desk.read_exact ..).mp readShifted
  obtain ⟨d⟩ := (data_exact shifted).mpr ⟨⟨desc.2.2⟩,passed⟩
  let t : File (docs ()) sarbash := ⟨_,desc,rfl,d⟩
  apply (from_documents ..).mpr
  intro i j
  cases i
  cases j
  rw [t.real,Desk.agrees_exact]
  exact ⟨fun _ _ _ a b => Option.some.inj (a.symm.trans b),
    fun _ _ _ a b => Option.some.inj (a.symm.trans b)⟩

end Example.Shifted

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
