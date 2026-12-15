import Audit.BookTraceLoanTimingExample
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
open Timing
theorem original_ok (c : Contract) (a b n g : Nat)
    (h : sample c = some (a,b,n,g)) (e : c.actions.all (dated c) = true) :
    Timing.supported (forms1 ()) c = true := by
  apply (Timing.supported_exact ..).mpr
  refine ⟨?_,List.all_eq_true.mp e⟩
  unfold sample at h
  cases eq : Capital.extract (forms1 ()) c with
  | error err => rw [eq] at h; contradiction
  | ok r => exact ⟨r,rfl⟩

theorem fits_later (c : Contract) (eq : sample c = some (0,200,200,0)) : Linked.fits (forms1 ()) c = true := by
  unfold sample at eq
  cases h : Capital.extract (forms1 ()) c with
  | error e => rw [h] at eq; contradiction
  | ok r =>
    rw [h] at eq
    simp only [Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨l,u,b,g⟩ := eq
    apply (Linked.fits_exact ..).mpr
    refine ⟨r,h,?_⟩
    simp only [floorAt,ceilingAt,l,u,b,g]
    decide

theorem later : project .afterLast afterDate = afterDate ∧
    project .fromLast afterDate = afterDate := ⟨rfl,rfl⟩

theorem strict_solution : Timing.common forms1 (fun _ => false) (fun _ : Bool => ())
    (fun b => if b then afterDate else onDate) .afterLast (fun _ => True) := by
  refine (Timing.common_exact ..).mpr ⟨accepted,trivial,?_⟩
  intro b
  simp only [testOne,Bool.and_eq_true]
  cases b
  · exact ⟨original_ok onDate 0 0 200 0 on_date rfl,
      fits_of_exact (project .afterLast onDate) 0 on_date_filtered⟩
  exact ⟨original_ok afterDate 0 200 200 0 after_date rfl,fits_later afterDate after_date⟩

theorem early_fails :
    ¬Timing.common forms1 (fun _ => false) id (fun _ => onDate) .fromLast (fun _ => True) := by
  intro h
  exact no_common h.2
end Example.LinkedCases

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
