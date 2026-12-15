import Audit.BookTraceLoanDueDomain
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
variable {I : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (C : (I → Cash → Nat) → Prop)

structure Case where
  file : I
  contract : Contract
  good : ready (fs file) contract = true
  reading : Option Timing.Reading

def version (x : Case fs) : Contract :=
  match x.reading with
  | none => x.contract
  | some r => Timing.project r x.contract

theorem input_ok (x : Case fs) : ready (fs x.file) (version fs x) = true := by
  unfold version
  cases x.reading with
  | none => exact x.good
  | some r => exact both _ _ x.good r

def together := exactFamily fs held (fun x : Case fs => x.file) (version fs) C

theorem together_exact : together fs held C ↔
    reconstructed fs held sarbash ∧ C (OriginTrace.totals fs) := by
  rw [together,family_exact]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,
    fun h => ⟨h.1,h.2,fun x => (ready_exact ..).mp (input_ok fs x)⟩⟩

theorem decide_all (test : (I → Cash → Nat) → Bool) (ids : List I) (cover : ∀ i, i ∈ ids) :
    testCash fs held ids test = true ↔ together fs held (fun x => test x = true) := by
  rw [together_exact,testCash,Bool.and_eq_true,primary105 _ _ _ cover]

end Due

namespace Example

theorem both_readings : Due.together forms1 (fun _ => false) (fun _ => True) :=
  (Due.together_exact ..).mpr ⟨accepted,trivial⟩

theorem future_readings : Due.together Future.docs (fun _ => false) (fun _ => True) :=
  (Due.together_exact ..).mpr ⟨Future.base,trivial⟩

end Example
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
