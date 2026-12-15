import Audit.BookTraceLoanAllocatedUnique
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
theorem result_for (c : Contract) (a b n : Nat)
    (h : inspect c = some (a,b,n,0)) :
    ∃ o, Capital.extract (docs ()) c = .ok o ∧ o.result.confirmed = n ∧ o.result.undecided = 0 := by
  unfold inspect at h
  cases t : Capital.extract (docs ()) c with
  | error err => rw [t] at h; contradiction
  | ok o =>
    rw [t] at h
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    exact ⟨o,rfl,h.2.2⟩

theorem distributed : Allocated.preciseResult (docs ()) splitDue 800 :=
  Allocated.cert (docs ()) splitDue 800 kept.1 rfl (result_for _ _ _ _ assigned) split_bounds

theorem on_first : Allocated.preciseResult (docs ()) oldest 700 :=
  Allocated.cert (docs ()) oldest 700 kept.2 rfl (result_for _ _ _ _ first_due) oldest_bounds

theorem together :
    Allocated.uniform docs (fun _ => false) (fun _ : Bool => ())
      (fun i => if i then splitDue else oldest) .afterLast (fun _ => True) := by
  refine Allocated.exact_family _ _ _ _ _ base trivial (fun i => if i then 800 else 700) ?_
  intro i
  cases i
  · exact on_first
  exact distributed
end Example.Shifted

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
