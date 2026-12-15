import Audit.BookTriggerExercise
namespace Obligations.Audit.BookTrigger
open PerformanceTerm ConditionalPerformance UnilateralExercise

variable {P A : Type}

theorem natural_bonus (c : Concert P) (paid fee : Nat) (liked : Bool) :
    (c.compellable fee = none ↔ c.fee ≤ fee) ∧
    (c.bonusWithBasis liked paid = paid ↔ paid = 0 ∨ (liked = true ∧ paid ≤ c.bonus)) ∧
    c.bonusWithBasis liked paid + (paid - c.bonusWithBasis liked paid) = paid := by
  cases liked <;> simp [Concert.compellable,Concert.bonusWithBasis,Money.paymentDuty] <;> omega

theorem fee_only (c : Concert P) (bonus fee : Nat) :
    ({c with bonus := bonus} : Concert P).compellable fee = c.compellable fee := rfl

theorem mandatory (k : SecuredLoan) (t : Trigger) (now : Nat)
    (guarded : k = .consumer ∨ k = .nonbusinessMortgage) (permitted : Bool) :
    accelerationByPriceDrop k true permitted t now = false := by
  rcases guarded with rfl|rfl <;> cases permitted <;> rfl

theorem purchase (p : PurchaseRight P A) (v : Trigger) (now : Nat) :
    availablePurchase p (.occurrence v) now = .ok (some p) ↔
      ∃ d, v.dateAsOf now = some d := by
  cases e : v.dateAsOf now <;> simp [availablePurchase,Condition.status,e]
  split <;> simp
  rename_i h
  split at h <;> contradiction

theorem invoice (v : Trigger) (now d : Nat) (h : v.dateAsOf now = some d)
    (allowance : Allowance) (cal : Calendar) :
    ConditionalPerformance.schedule (.occurrence v) allowance cal now =
      .ok (.determined (allowance.window cal d)) := by
  simp [ConditionalPerformance.schedule,Condition.status,h]

theorem selected_period (p q lead now : Nat) (delivery : Delivery) :
    skipPeriod p q lead delivery now = true ↔
    p = q ∧ ∃ d, delivery.day = some d ∧ d ≤ now ∧ d + lead ≤ p := by
  unfold skipPeriod
  cases delivery.day <;> simp [Option.any]

theorem reduction (r : RateReview) (day cut : Nat) (d : Nat)
    (seen : r.change.dateAsOf cut = some d) (started : d ≤ day)
    (falls : r.revisedIndexBps < r.originalIndexBps) :
    r.rateAt day cut =
      .reduced (r.originalLoanBps * r.revisedIndexBps) r.originalIndexBps r.positiveIndex := by
  simp [RateReview.rateAt,seen,started,Nat.not_le_of_gt falls,Option.any]

end Obligations.Audit.BookTrigger
