import Obligations.BankPayment
import Obligations.Discharge
import Obligations.DelayMoney
import Obligations.Impossibility
import Obligations.PerformanceInKind
import Obligations.ReciprocalPerformance
import Obligations.SolidaryCreditors

namespace Obligations.Audit.SystematicPerformance
open ConditionalPerformance PerformanceTerm

/-- Суд признал конкретное действие юридически ненаступившим. Хронология
самостоятельных подтверждений не установлена. Сравниваем положительное
и отрицательное условие на одном доказательстве. -/
theorem courtFindingAndOmission :
    let fact : Trigger := ⟨some 11, some ⟨20, none⟩⟩
    (Condition.occurrence fact).status 19 = .met 11 ∧
    (Condition.omission 15 fact none).status 19 = .failed ∧
    (Condition.occurrence fact).status 20 = .failed ∧
    (Condition.omission 15 fact none).status 20 = .evidenceMissing ∧
    (Condition.omission 15 fact (some 15)).status 20 = .met 15 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

open ReciprocalPerformance in
theorem anticipatoryRefusalWithFutureTrigger :
    let job : Exchange String Nat := ⟨"исполнитель", "заказчик", 1, 100,
      by decide, by decide, id, id⟩
    let terms (d : Deadline) : Terms :=
      { deadline := fun side => match side with
        | .provider => d
        | .customer => .afterFullCounterperformance .immediate }
    let cal : Calendar := {}
    let fixed := Deadline.agreed (.fixed ⟨11, 13, by decide⟩)
    let event := Deadline.agreed (.afterEvent ⟨some 10, none⟩ (.calendarDays 3 (by decide)))
    let risk : Forecast := ⟨.provider, 5, 1, none, 6, by decide, .received 6⟩
    fixed.period job [] .provider cal 10 = event.period job [] .provider cal 10 ∧
    exercised job (terms fixed) [] .customer .refuse (some risk) (.received 7) 100 7 = .ok 100 ∧
    exercised job (terms event) [] .customer .refuse (some risk) (.received 7) 100 7 = .ok 0 ∧
    exercised job (terms event) [] .customer .refuse (some risk) (.received 10) 100 10 = .ok 100 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

open BankPayment DesignatedPayment PaymentAllocation in
theorem bankTransferAndComponents :
    let s : Sales String String Nat := ⟨"продавец", "покупатель",
      ⟨"А", 17, 120, 8, .unsecured⟩, ⟨"Б", 18, 120, 8, .unsecured⟩, by decide⟩
    let opening : Accounts s := ⟨s.opening, { costs := 2000, useInterest := 3000 }, {}⟩
    let wire : Wire Nat String := ⟨1, 2, "Пермь", some 12, some 13⟩
    let balances := fun day => (wire.accountsAsOf opening "А" 10000 day).map
      (fun a => (a.debt .first, a.debt .second))
    balances 11 = .ok (⟨2000,3000,12000,0⟩, ⟨0,0,12000,0⟩) ∧
    balances 12 = .ok (⟨0,0,7000,0⟩, ⟨0,0,12000,0⟩) ∧
    balances 13 = balances 12 := by
  exact ⟨rfl, rfl, rfl⟩

open SolidaryCreditors in
theorem successiveDemandsHaveNoPriority :
    let terms : Terms 2 := ⟨1, fun _ => 0⟩
    let first : Demand 2 := ⟨0, .received 5, true⟩
    let second : Demand 2 := ⟨1, .received 10, true⟩
    direction terms [first, second] 9 = .one 0 ∧
    direction terms [first, second] 10 = .competing ∧
    direction terms [second, first] 10 = .competing := by
  exact ⟨rfl, rfl, rfl⟩


open Discharge BankPayment DesignatedPayment PaymentAllocation in
theorem principalDischargeNeedsNetAmount :
    let s : Sales String String Nat := ⟨"продавец", "покупатель",
      ⟨"А", 17, 120, 8, .unsecured⟩, ⟨"Б", 18, 120, 8, .unsecured⟩, by decide⟩
    let opening : Accounts s := ⟨s.opening, { costs := 2000, useInterest := 3000 }, {}⟩
    let wire : Wire Nat String := ⟨1, 2, "Пермь", some 12, some 13⟩
    let price : Security.Installments String String :=
      ⟨"цена",s.buyer,s.seller,1,12000,[⟨8,12000⟩],by decide,[]⟩
    let due : Duty String String :=
      ⟨{schedule := Delay.Schedule.ofInstallments "А" "просрочка" price 9 ⟨30,0⟩}, true⟩
    let book (allocated : Nat) : Book String String :=
      { duties := [due], records := (wireRecord wire (s.sale .first) "А" "цена" "перевод"
          0 allocated 0 (.decided true ⟨12,0⟩)).toList }
    let priceBalance := fun (paid day : Nat) => (wire.accountsAsOf opening "А" paid day).map
      (fun a => (a.debt .first).principal)
    priceBalance 10000 12 = .ok 7000 ∧
    (book 5000).remaining due.target ⟨11,0⟩ ⟨12,0⟩ = .ok 12000 ∧
    (book 5000).remaining due.target ⟨12,0⟩ ⟨12,0⟩ = .ok 7000 ∧
    (book 10000).remaining due.target ⟨12,0⟩ ⟨12,0⟩ = .ok 2000 ∧
    priceBalance 17000 12 = .ok 0 ∧
    (book 12000).remaining due.target ⟨12,0⟩ ⟨12,0⟩ = .ok 0 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

section
open PerformanceInKind Discharge Impossibility
open ClaimTransfer.Statutory (Evidence)

private def painting : DatedDuty String String :=
  ⟨⟨"продавец","покупатель",.perform "передать картину"⟩,5,.pending⟩

private def hearing : PerformanceInKind.Case String String :=
  ⟨painting,10,⟨True,False,False⟩,fun _ => False,True⟩

def paintingAward : CourtRecord hearing :=
  .periodicAward
    ⟨⟨⟨by decide,trivial⟩,fun ⟨_, impossible⟩ => impossible⟩,
      ⟨trivial,fun h => h.1⟩⟩ trivial 10 (by decide) 2 (by decide)

def paintingLoss : Impossibility.Loss String :=
  let yes := Evidence.decided true ⟨15,0⟩
  let no := Evidence.decided false ⟨15,0⟩
  {id := "гибель", target := ⟨"продажа","картина","продавец","покупатель"⟩, when := ⟨15,0⟩, occurred := yes,
     means := ⟨no,no,yes⟩, debtorRisk := .assessed yes, otherCreditorRisk := no,
     creditorCausedByFault := no}

private def impossibilityAt (day : Nat) := do
  let duty : Duty String String :=
    ⟨{schedule := Delay.Schedule.ofDatedDuty "продажа" "картина" "просрочка" painting ⟨1,0⟩ ⟨40,0⟩},false⟩
  let r ← paintingLoss.apply {duties := [duty]} ⟨day,0⟩ ⟨30,0⟩
  return (r.status, ← r.inKind)

/-- Одна обязанность служит источником судебного акта и расписания утраты.
Картину нельзя передать, хотя денежная ответственность продавца сохраняется. -/
theorem courtPenaltyAfterPermanentImpossibility :
    impossibilityAt 14 = .ok (.unaffected,1) ∧
    impossibilityAt 16 = .ok (.riskRemains,0) ∧
    impossibilityAt 20 = .ok (.riskRemains,0) ∧
    paintingAward.accrued 16 = 12 ∧ paintingAward.accrued 20 = 20 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end

end Obligations.Audit.SystematicPerformance
