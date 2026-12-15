import Audit.BookCoercionIncentive
namespace Obligations.Audit.BookCoercion
open PerformanceInKind BookFill BookFill.ChargeTests BookReadings

variable {P A : Type} (c : Case P A) (start : Nat) (after : c.asOf ≤ start)
  (xs : List Observation)

def effective (record : CourtRecord c) (samples : List Observation) :=
  ∀ x ∈ samples, x.gain < record.accrued x.day

theorem incentive_exact (basis : c.BasisForOrder) (request : c.penaltyRequestedByCreditor)
    (rate : Nat) (positive : 0 < rate) :
    effective c (.periodicAward basis request start after rate positive) xs ↔
      ∃ n, threshold c.obligation.history start xs = some n ∧ n ≤ rate := by
  rw [threshold_exact,and_iff_right positive]
  rfl

theorem discretion (basis : c.BasisForOrder) (request : c.penaltyRequestedByCreditor)
    (rate : Nat) (positive : 0 < rate) (day : Nat)
    (late : 0 < c.obligation.history.missedPeriods start day) :
    ∃ a b : CourtRecord c, a.accrued day = 0 ∧ 0 < b.accrued day ∧
      ∀ ordinary, BothMonetaryGrounds b day ordinary ↔ ordinary := by
  let b := CourtRecord.periodicAward basis request start after rate positive
  have pos : 0 < b.accrued day := Nat.mul_pos positive late
  exact ⟨.inKindOnly basis,b,rfl,pos,fun _ => and_iff_right pos⟩

theorem no_period (basis : c.BasisForOrder) (request : c.penaltyRequestedByCreditor)
    (stop : threshold c.obligation.history start xs = none) (rate : Nat) (positive : 0 < rate) :
    ¬ effective c (.periodicAward basis request start after rate positive) xs := by
  rw [incentive_exact,stop]
  simp

theorem discretion_cap (basis : c.BasisForOrder) (request : c.penaltyRequestedByCreditor)
    (cap : Nat) (permitted : Nat → Prop)
    (range : ∀ r, 0 < r → (permitted r ↔ r ≤ cap)) :
    (∃ rate, ∃ pos : 0 < rate, permitted rate ∧
      effective c (.periodicAward basis request start after rate pos) xs) ↔
      ∃ n, threshold c.obligation.history start xs = some n ∧ n ≤ cap := by
  rw [← ceiling_exact]
  constructor
  · rintro ⟨r,p,ok,h⟩
    exact ⟨r,p,(range r p).mp ok,h⟩
  rintro ⟨r,p,le,h⟩
  exact ⟨r,p,(range r p).mpr le,h⟩

end Obligations.Audit.BookCoercion
