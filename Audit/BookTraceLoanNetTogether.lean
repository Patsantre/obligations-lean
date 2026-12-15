import Audit.BookTraceLoanNetOverlap
import Audit.BookTraceLoanNetCatalogue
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

namespace Net
theorem cert (f : Desk.Form Party Bank) (c : Contract) (n v : Nat)
    (e : Timing.project .afterLast c = c) (d : c.actions.all (Timing.dated c) = true)
    (h : ∃ o, extract f c = .ok o ∧ o.result.confirmed = n ∧ o.result.undecided = v)
    (q : (ask f c).map (fun x => (minimum x,maximum x)) = some (n,n+v)) :
    checkRow (read f c .afterLast) = true := by
  obtain ⟨o,t,firm,extra⟩ := h
  cases u : ask f c with
  | none => rw [u] at q; contradiction
  | some x =>
    rw [u] at q
    simp only [Option.map,Option.some.injEq,Prod.mk.injEq] at q
    apply (checkRow_exact ..).mpr
    refine ⟨⟨x,o.result⟩,?_,?_⟩
    · unfold sourced
      rw [e]
      exact ⟨by rw [Timing.supported,t]; exact d,⟨o,t,rfl⟩,u⟩
    simp only [faithful,firm,extra]
    exact q
end Net

namespace Example.Overlap
theorem result_for (c : Contract) (a b n v : Nat)
    (h : LinkedCases.sample c = some (a,b,n,v)) :
    ∃ o, Capital.extract (forms1 ()) c = .ok o ∧ o.result.confirmed = n ∧ o.result.undecided = v := by
  unfold LinkedCases.sample at h
  cases t : Capital.extract (forms1 ()) c with
  | error err => rw [t] at h; contradiction
  | ok o =>
    rw [t] at h
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    exact ⟨o,rfl,h.2.2⟩

theorem solved : Net.exactFamily forms1 (fun _ => false) (fun _ : Bool => ())
    sets .afterLast (fun _ => True) := by
  refine (Net.family_exact ..).mpr ⟨accepted,trivial,?_⟩
  intro b
  cases b
  · exact Net.cert (forms1 ()) (sets false) 300 0 rfl rfl (result_for _ _ _ _ _ overlap) new_overlap
  exact Net.cert (forms1 ()) (sets true) 400 0 rfl rfl (result_for _ _ _ _ _ disjoint) new_disjoint
end Example.Overlap

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
