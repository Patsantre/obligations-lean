import Audit.BookTraceLoanLinkedExample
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
theorem fits_of_exact (c : Contract) (n : Nat) (eq : sample c = some (n,n,n,0)) :
    Linked.fits (forms1 ()) c = true := by
  unfold sample at eq
  cases h : Capital.extract (forms1 ()) c with
  | error e => rw [h] at eq; contradiction
  | ok r =>
    rw [h] at eq
    simp only [Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨l,u,b,g⟩ := eq
    apply (Linked.fits_exact ..).mpr
    refine ⟨r,h,?_⟩
    simp only [floorAt,ceilingAt,l,u,b,g,Nat.add_zero,Nat.max_self,Nat.min_self]
    exact Nat.le_refl _

theorem solved : Linked.common forms1 (fun _ => false) (fun _ : Bool => ())
    (fun b => if b then mixed else reminder) (fun _ => True) := by
  refine (Linked.common_exact ..).mpr ⟨accepted,trivial,?_⟩
  intro b
  cases b
  · exact fits_of_exact reminder 0 alone
  exact fits_of_exact mixed 100 together
end Example.LinkedCases

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
