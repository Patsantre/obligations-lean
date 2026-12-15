import Audit.BookYieldPeriod
namespace Obligations.Audit.BookYield
open Consistency Composition InterestForUse UseInterestConsistency
open BookFill BookFill.ChargeTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable (y : Block.values (tillBlock counter))
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "R" => BookUse.result BookWireTests.w BookUseTests.row

theorem original_iff (f : Facts) :
    Witness period (assess f) (.ok R) ↔ fits f := by
  rw [← charges]
  have equal : (assess f).cut.day = 1 := rfl
  constructor
  · intro h
    have e := h.1.1
    change Except.ok R = calculated (assess f).history (assess f).cut.day at e
    unfold calculated at e
    rw [equal] at e
    cases t : accrued (assess f).history 1 with
    | error err => rw [t] at e; contradiction
    | ok n =>
      rw [t] at e
      have u := congrArg (fun z : Except Issue Balances => z.toOption.map
        (fun a => a.original.useInterest)) e
      change some 20 = some (0+n) at u
      rw [Nat.zero_add] at u
      rw [← Option.some.inj u]
  intro h
  obtain ⟨z,v⟩ := period_realizable (assess f) (by change Surety.Moment.before _ _ = false; rfl)
  have e := v.1.1
  change z = calculated (assess f).history (assess f).cut.day at e
  unfold calculated at e
  rw [equal,h] at e
  change z = .ok R at e
  rw [← e]
  exact v

theorem compare (h : Block.solved T BookReadings.sarbash (tillBlock counter) (tillSource counter) y)
    (f : Facts) : Witness period (assess f) (y .use) ↔ fits f := by
  have e : y .use = Except.ok R := (h .use).1.1
  rw [e,original_iff]

end Obligations.Audit.BookYield
