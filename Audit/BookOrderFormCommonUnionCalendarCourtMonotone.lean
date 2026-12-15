import Audit.BookOrderFormCommonUnionCalendarCourtAllQueries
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

open PortionPartitionConsistency

theorem cumulative (docs : List (Voucher P)) (debt : DebtId) (t u : Moment)
    (later : u.before t = false) (area : Subsidiary.Portion) :
    answer docs debt t area ≤ answer docs debt u area := by
  let spans := throughDate (ledger docs) debt
  have carry (x : Nat) (m : (spans t).any (·.has x) = true) :
      (spans u).any (·.has x) = true := by
    obtain ⟨p,h,hit⟩ := List.any_eq_true.mp m
    obtain ⟨z,k,rfl⟩ := List.mem_map.mp h
    obtain ⟨inBook,prev⟩ := List.mem_filter.mp k
    refine List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨inBook,?_⟩,rfl⟩,hit⟩
    simp [Moment.before] at prev later ⊢
    omega
  change area.covered (spans t) ≤ area.covered (spans u)
  rw [covered_exact,covered_exact]
  generalize area.hi - area.lo = n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [unitSum,unitSum]
    apply Nat.add_le_add ih
    split
    · rename_i h
      rw [if_pos (carry _ h)]
      exact Nat.le_refl _
    exact Nat.zero_le _

open ChargeTests BookSanctionTests
def sampleValue (xs : List (Voucher String)) (t : Moment) :=
  answer xs OrderAudit.raw.debt t ⟨200,300⟩

theorem separateOnly (delta : Observed) :
    (∃ vs, vs.map Voucher.ref = standard.map Voucher.ref ∧ checkAll delta vs = some true ∧
      sampleValue vs ⟨5,2⟩ = 100) ∧
    (∃ vs, vs.map Voucher.ref = standard.map Voucher.ref ∧ checkAll delta vs = some true ∧
      sampleValue vs ⟨5,3⟩ = 0) ∧
    ¬ ∃ vs, sampleValue vs ⟨5,2⟩ = 100 ∧ sampleValue vs ⟨5,3⟩ = 0 := by
  refine ⟨⟨standard,rfl,(swap_counterexample delta).2.1,rfl⟩,
    ⟨Vouchers.alternate,rfl,alternate_ok delta,rfl⟩,?_⟩
  rintro ⟨vs,h,k⟩
  have m : sampleValue vs ⟨5,2⟩ ≤ sampleValue vs ⟨5,3⟩ :=
    cumulative vs _ ⟨5,2⟩ ⟨5,3⟩ rfl _
  omega

end Recovered
end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
