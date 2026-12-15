import Audit.BookSparsePriorRaw
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

namespace Payments
open BookChronology SuretyConsistency Intake.OriginTrace Intake.OriginTrace.Capital
open Surety (PaymentSplit)
variable {T : Type}

namespace Prior
variable (es : I → Episode T) (hold : Request → Bool) (prev : Selection)

open Chain

def middle (u : Request) := decide (u.history.concurrent = 10 ∧ u.history.lower = 0)
def frozen (_ : Request) := true

theorem retained_two : review (archive 2) nodes middle (fun _ => 2) cover = some .accepted := by
  rw [evaluated _ _ _ _ _ (sequence 2) (fun i => (parse_exact ..).mp (real_two i))]
  rfl

theorem incompatible_zero : review (archive 2) nodes middle minimum cover = some .revise := by
  rw [evaluated _ _ _ _ _ (sequence 2) (fun i => (parse_exact ..).mp (real_two i))]
  rfl

theorem not_repaired : review (archive 8) nodes frozen minimum cover = some .conflict := by
  rw [evaluated _ _ _ _ _ (sequence 8) (fun i => (parse_exact ..).mp (real i))]
  rfl

theorem invalid : review (fun i => {archive 2 i with day := 8}) nodes frozen minimum cover = none := by
  rfl
end Prior
end Payments
end Obligations.Audit.BookFill.Sparse
