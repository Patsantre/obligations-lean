import Audit.BookTermsRent
namespace Obligations.Audit.BookTerms
open Consistency Composition

open UnilateralExercise UnilateralConsistency

/-- Отдельная реконструкция зачёта платы. Внесённое относится только
к этому основанию. Сумма сверх начисленного остаётся нераспределённой. -/
structure Balance where
  credited : Nat
  remaining : Nat
  surplus : Nat
  deriving DecidableEq

def settle (due : Option Nat) (paid : Nat) : Option Balance :=
  due.map fun amount => ⟨min paid amount,amount - paid,paid - amount⟩

theorem preserved (due : Option Nat) (paid : Nat) :
    settle due paid = none ↔ due = none := by cases due <;> simp [settle]

theorem balance_exact (amount paid : Nat) (b : Balance) :
    settle (some amount) paid = some b ↔
      b.credited + b.remaining = amount ∧ b.credited + b.surplus = paid ∧
        (b.remaining = 0 ∨ b.surplus = 0) := by
  rcases b with ⟨x,y,z⟩
  simp [settle]
  omega

variable {P A : Type} (h : History P A) (day paid : Nat)

theorem readings :
    settle (assessedFee h day .sarbash) paid ≠ settle (assessedFee h day .plenum54) paid ↔
      h.agreement.inEffect h.notice day = true ∧ h.agreement.business = .both ∧
      (h.agreement.grant h.notice.act).agreedFee ≠ 0 ∧ exceptionApplies h = true := by
  simp only [assessedFee,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc]
  split <;> simp_all [settle]

theorem exceptional (on : h.agreement.inEffect h.notice day = true)
    (both : h.agreement.business = .both) (fee : 0 < (h.agreement.grant h.notice.act).agreedFee)
    (special : h.agreement.origin h.notice.act = some .mandatoryLaw ∨ h.notice.causedByOtherBreach = true) :
    settle (assessedFee h day .sarbash) paid = none ∧
    settle (assessedFee h day .plenum54) paid = some ⟨0,0,paid⟩ := by
  obtain ⟨openFee,zero⟩ := exceptionalFeeByReading h day on both fee special
  simp [openFee,zero,settle]

def subscription (monthly wait : Nat) (delivered : Delivery) : History String Unit :=
  ⟨⟨"годовая подписка","абонент","исполнитель",.both,
    fun _ => {clause := true, noticeDays := wait, agreedFee := monthly}⟩,
    ⟨(),delivered,true,false⟩⟩

theorem subscription_exact (monthly wait received : Nat) (r : Reading) :
    assessedFee (subscription monthly wait (.received received)) day r =
      some (if received + wait ≤ day then monthly else 0) := by
  cases r <;> simp [assessedFee,subscription,exceptionApplies,Agreement.feeIncurred,
    Agreement.inEffect,Agreement.effectiveDay,Agreement.origin,Delivery.day]

theorem exit_after_notice (l : LeaseChange.Lease P) (n : Notice l.agreement)
    (term : n.act = .terminate) (period : LeaseChange.Period)
    (due : period.payableOn ≤ day) (origin : l.agreement.origin n.act = some .contract)
    (del : n.delivery.day = some received) (valid : n.exerciseOtherwiseProper = true) :
    l.collectible n period day =
      if received + (l.agreement.grant n.act).noticeDays ≤ period.firstDay then 0 else l.initialRent := by
  have whenOn := effectiveFromDelivery _ n _ period.firstDay origin del valid
  by_cases on : l.agreement.inEffect n period.firstDay = true
  · rw [if_pos (whenOn.mp on)]
    simp [LeaseChange.Lease.collectible,LeaseChange.Lease.rateAt,on,term,Nat.not_lt_of_ge due]
  rw [if_neg (mt whenOn.mpr on)]
  exact LeaseChange.earlierPeriodKeepsRate l n period day (Bool.eq_false_iff.mpr on) due none

end Obligations.Audit.BookTerms
