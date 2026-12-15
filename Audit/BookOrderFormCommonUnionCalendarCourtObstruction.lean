import Audit.BookOrderFormCommonUnionCalendarCourtJoint
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace Common
open Timeline Timeline.Slices Timeline.Slices.Vouchers
namespace Union
namespace Calendar
namespace Court
open Damages.DefaultInterest CurrencyClause
namespace Recovered

variable {X Q : Type} (holds : Q → X → Prop)

theorem obstruction (xs : List X) (fail : ¬ ∃ x ∈ xs, ∀ q, holds q x) :
    ∃ qs : List Q, qs.length ≤ xs.length ∧ ¬ ∃ x ∈ xs, ∀ q ∈ qs, holds q x := by
  induction xs with
  | nil => exact ⟨[],Nat.le_refl _,by simp⟩
  | cons x xs ih =>
    have bad : ∃ q, ¬ holds q x := by
      apply Classical.byContradiction
      intro h
      exact fail ⟨x,.head _,fun q => Classical.byContradiction (fun n => h ⟨q,n⟩)⟩
    obtain ⟨q,m⟩ := bad
    obtain ⟨qs,b,rest⟩ := ih (by
      rintro ⟨y,h,ok⟩
      exact fail ⟨y,.tail _ h,ok⟩)
    refine ⟨q :: qs,Nat.succ_le_succ b,?_⟩
    rintro ⟨y,n,ok⟩
    rcases List.mem_cons.mp n with rfl|e
    · exact m (ok q (.head _))
    exact rest ⟨y,e,fun k h => ok k (.tail _ h)⟩

theorem bounded (xs : List X) :
    (∃ x ∈ xs, ∀ q, holds q x) ↔
      ∀ qs : List Q, qs.length ≤ xs.length → ∃ x ∈ xs, ∀ q ∈ qs, holds q x := by
  constructor
  · rintro ⟨x,m,h⟩ _ _
    exact ⟨x,m,fun q _ => h q⟩
  intro finite
  apply Classical.byContradiction
  intro h
  obtain ⟨qs,len,bad⟩ := obstruction holds xs h
  exact bad (finite qs len)

end Recovered
end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
