import Obligations.ConditionalPerformance

namespace Obligations.ConditionalExamples
open ConditionalPerformance PerformanceTerm UnilateralExercise

private def invoice (delivery : Delivery) : Condition := .occurrence ⟨delivery.day, none⟩
private def purchase : Sale String String := ⟨"поставщик", "покупатель", "прибор", 24000⟩
private def due (delivery : Delivery) (asOf : Nat) :=
  (schedule (invoice delivery) .immediate {} asOf).map fun sched =>
    (sched.dated purchase.payment .pending).map fun d => (d.duty.debtor, d.duty.creditor, d.dueDay)

example :
    due .undelivered 15 = .ok none ∧ due (.received 7) 6 = .ok none ∧
    due (.deemedDelivered 7) 7 = .ok (some ("покупатель", "поставщик", 7)) := ⟨rfl, rfl, rfl⟩

-- Обусловленный отказ от аренды после выигрыша конкурса. Для двух
-- предпринимателей согласованы пять дней с доставки уведомления.
private def lease : Agreement String Unit :=
  ⟨"аренда", "арендатор", "арендодатель", .both, fun _ => {clause := true, noticeDays := 5}⟩
private def exitNotice (day : Nat) : Notice lease := ⟨(), .received day, true, false⟩
private def won : Condition := .occurrence ⟨some 7, none⟩
example :
    exerciseDay won lease (exitNotice 6) 20 = .ok none ∧
    exerciseDay won lease (exitNotice 8) 12 = .ok none ∧
    exerciseDay won lease (exitNotice 8) 13 = .ok (some 13) := ⟨rfl, rfl, rfl⟩

example :
    let right : PurchaseRight String String := ⟨"участник Б", "участник А", "доля А", 75000⟩
    let specifiedVote : Condition := .occurrence ⟨some 9, none⟩
    availablePurchase right specifiedVote 8 = .ok none ∧
    availablePurchase right specifiedVote 9 = .ok (some right) ∧
    skipPeriod 20 20 3 (.received 17) 20 = true ∧
    skipPeriod 20 20 3 (.received 18) 20 = false ∧
    skipPeriod 30 20 3 (.received 17) 30 = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Стороны отдельно обусловили право отсутствием действия до конца дня 7.
-- Запрос недостающих сведений отличается от установленного своевременного действия.
example :
    (Condition.omission 7 ⟨none, none⟩ (some 7)).status 6 = .waiting ∧
    (Condition.omission 7 ⟨none, none⟩ none).status 7 = .evidenceMissing ∧
    (Condition.omission 7 ⟨some 7, none⟩ (some 8)).status 8 = .failed ∧
    (Condition.omission 7 ⟨some 8, none⟩ (some 8)).status 8 = .met 7 := ⟨rfl, rfl, rfl, rfl⟩

private def review : RateReview := ⟨1500, 1000, by decide, 800, ⟨some 3, none⟩⟩
private def accrual (r : RateReview) (asOf : Nat) :=
  (r.interest 3650000 0 asOf (fun _ => .common)).map fun v => (v.numerator, v.denominator)

-- Два дня по 15 ₽ и три по 12 ₽. В варианте с судебным признанием на
-- день 4 известна первоначальная ставка, в день 5 признана дата 3.
example :
    let later := {review with change := ⟨none, some ⟨5, some 3⟩⟩}
    accrual review 5 = .ok (6600, 1) ∧ accrual later 4 = .ok (6000, 1) ∧
      accrual later 5 = .ok (6600, 1) ∧
      ({review with revisedIndexBps := 1200}).rateAt 5 5 = .whole 1500 ∧
      accrual {review with revisedIndexBps := 801} 5 = .ok (13209, 2) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example :
    let drop : Trigger := ⟨some 4, none⟩
    accelerationByPriceDrop .nonbusinessMortgage true true drop 8 = false ∧
      accelerationByPriceDrop .consumer true true drop 8 = false ∧
      accelerationByPriceDrop .other true true drop 3 = false ∧
      accelerationByPriceDrop .other true true drop 4 = true := ⟨rfl, rfl, rfl, rfl⟩

example :
    let concert : Concert String := ⟨"заказчик", "музыкант", 10000, 3000⟩
    concert.compellable 0 = some ⟨"заказчик", "музыкант", .perform 10000⟩ ∧
      concert.compellable 10000 = none ∧ concert.bonusWithBasis true 3000 = 3000 :=
  ⟨rfl, rfl, rfl⟩

end Obligations.ConditionalExamples
