import Obligations.DatedDuty
import Obligations.SeveralDebtors

/-! Сарбаш, гл. 1, § 6, с. 32–35. Рассматриваем подлежащую исполнению
неденежную обязанность. Квалификация препятствий к понуждению, размер
судебной неустойки и отнесение периода к просрочке задаются извне. -/

namespace Obligations.PerformanceInKind

inductive ExceptionSource where
  | civilCode | otherStatute | contract | natureOfDuty

structure Case (Party Act : Type) where
  obligation : DatedDuty Party Act
  asOf : Nat
  claimFacts : SeveralDebtors.ClaimFacts
  excludesCoercion : ExceptionSource → Prop
  penaltyRequestedByCreditor : Prop

variable {Party Act : Type} (c : Case Party Act)

def Case.BasisForCoercion : Prop :=
  c.obligation.DueAndOutstanding c.asOf ∧ ¬ ∃ source, c.excludesCoercion source

def Case.MayDemandInKind (who against : Party) (what : Content Act) : Prop :=
  c.obligation.duty.MatchesClaim who against what ∧ c.BasisForCoercion

/-- Наличие самой обязанности совместимо с препятствием к судебному понуждению. -/
theorem exceptionBarsCoercion (source : ExceptionSource) (h : c.excludesCoercion source) :
    c.obligation.duty.MatchesClaim c.obligation.duty.creditor c.obligation.duty.debtor c.obligation.duty.content ∧
    ¬ c.MayDemandInKind c.obligation.duty.creditor c.obligation.duty.debtor c.obligation.duty.content := by
  exact ⟨⟨rfl, rfl, rfl⟩, fun claim => claim.2.2 ⟨source, h⟩⟩

/-- При положительном решении предполагаем также действительность требования
и отсутствие своевременно заявленной истекшей давности по этому требованию. -/
def Case.BasisForOrder : Prop := c.BasisForCoercion ∧ c.claimFacts.PassesTwoChecks

/-- Какие судебные акты имеются на рассматриваемый момент. Состояние inKindOnly
охватывает и ситуацию до отдельного заявления о неустойке. Для расчётного примера
суд установил положительную постоянную ставку за каждый полный период просрочки. -/
inductive CourtRecord (c : Case Party Act) where
  | noInKindOrder
  | inKindOnly (basis : c.BasisForOrder)
  | periodicAward (basis : c.BasisForOrder) (request : c.penaltyRequestedByCreditor)
      (start : Nat) (afterJudgment : c.asOf ≤ start) (rate : Nat) (positive : 0 < rate)

variable {c}

/-- Сумму считаем из содержания судебного акта и истории именно присуждённой
обязанности. start — граница, после которой суд предписал считать полные периоды. -/
def CourtRecord.accrued (record : CourtRecord c) (asOf : Nat) : Nat :=
  match record with
  | .noInKindOrder | .inKindOnly _ => 0
  | .periodicAward _ _ start _ rate _ => rate * c.obligation.history.missedPeriods start asOf

theorem noRequestNoAccrual (noRequest : ¬ c.penaltyRequestedByCreditor)
    (record : CourtRecord c) (asOf : Nat) : record.accrued asOf = 0 := by
  cases record with
  | noInKindOrder | inKindOnly => rfl
  | periodicAward _ request _ _ _ _ => exact (noRequest request).elim

theorem noOrderAfterPersonalDefence (fails : ¬ c.claimFacts.PassesTwoChecks)
    (record : CourtRecord c) : record = .noInKindOrder := by
  cases record with
  | noInKindOrder => rfl
  | inKindOnly basis | periodicAward basis _ _ _ _ _ => exact (fails basis.2).elim

/-- Полное исполнение останавливает дальнейшие начисления, сохраняя сумму
за полные периоды просрочки по судебному акту. -/
theorem accrualAfterCompliance (basis : c.BasisForOrder) (request : c.penaltyRequestedByCreditor)
    (start rate : Nat) (afterJudgment : c.asOf ≤ start) (positive : 0 < rate)
    (event : PerformanceEvent) (done : c.obligation.history = .fulfilled event)
    (asOf : Nat) (afterDelivery : event.day ≤ asOf) :
    (CourtRecord.periodicAward basis request start afterJudgment rate positive).accrued asOf =
      rate * (event.day - start) := by
  simp [CourtRecord.accrued, done, PerformanceHistory.missedPeriods, Nat.min_eq_right afterDelivery]

/-- ordinaryGrounds означает доказанные основания конкретной меры ответственности
за исходное нарушение. Взыскание по двум основаниям рассматривается до уплаты сумм. -/
def BothMonetaryGrounds (record : CourtRecord c) (asOf : Nat) (ordinaryGrounds : Prop) : Prop :=
  0 < record.accrued asOf ∧ ordinaryGrounds

theorem liabilityAfterCompliance (basis : c.BasisForOrder) (requested : c.penaltyRequestedByCreditor)
    (start rate : Nat) (afterJudgment : c.asOf ≤ start) (positive : 0 < rate)
    (event : PerformanceEvent) (done : c.obligation.history = .fulfilled event)
    (late : start < event.day) (asOf : Nat) (afterDelivery : event.day ≤ asOf) (ordinaryGrounds : Prop) :
    BothMonetaryGrounds (.periodicAward basis requested start afterJudgment rate positive)
      asOf ordinaryGrounds ↔ ordinaryGrounds := by
  unfold BothMonetaryGrounds
  rw [accrualAfterCompliance basis requested start rate afterJudgment positive event done asOf afterDelivery]
  exact ⟨And.right, fun grounds => ⟨Nat.mul_pos positive (by omega), grounds⟩⟩

end Obligations.PerformanceInKind
