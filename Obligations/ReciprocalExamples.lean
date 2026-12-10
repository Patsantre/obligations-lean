import Obligations.ReciprocalPerformance

namespace Obligations.ReciprocalExamples
open ReciprocalPerformance PerformanceTerm

private def sale : Sale String (String × Nat) := ⟨"поставщик", "покупатель", ("прибор", 10), 120000⟩
private def order := Exchange.ofSale sale 12000 (by decide) (by decide) (by decide)
private def fixed (day : Nat) : Deadline := .agreed (.fixed ⟨day, day, Nat.le_refl _⟩)
private def afterSupply : Terms := ⟨fun side => fixed (if side = .provider then 10 else 12),
  {}, .exchange, fun _ _ => .proportional, fun _ => false⟩
private def receipts : Journal := [⟨.provider, 10, 4⟩, ⟨.customer, 11, 24000⟩]
private def hold : Declaration := ⟨.suspend, .received 11, 72000, none⟩
private def special : Terms := {afterSupply with scope := fun side measure =>
  if side = .customer ∧ measure = .suspend then .untilFull else .proportional}

-- Цена каждого прибора равна 12 тыс. рублей. Покупатель получил четыре,
-- заплатил за два. Приостановить можно оплату шести недостающих приборов.
example :
    order.obligation .provider 10 = sale.delivery ∧ order.obligation .customer 120000 = sale.payment ∧
    remaining order receipts .customer 13 = 96000 ∧
    protection order afterSupply receipts .customer .suspend none 13 = .ok ⟨72000, .unnecessary⟩ ∧
    suit order afterSupply receipts .provider 24000 13 (some hold) =
      .ok (.passes328 ⟨"покупатель", "поставщик", .perform (.pay 24000)⟩) ∧
    suit order afterSupply receipts .provider 96000 13 (some hold) =
      .ok (.limitedByDeclaration .suspend 24000) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- После восполнения партии приостановление утрачивает основание. Частичный
-- отказ в альтернативном случае состоялся по доставке извещения. Добровольное
-- принятие нового исполнения в отказанной части в этот вариант не входит.
example :
    let cured := ⟨.provider, 15, 6⟩ :: receipts
    exercised order afterSupply cured .customer .suspend none (.received 11) 72000 14 = .ok 72000 ∧
    exercised order afterSupply cured .customer .suspend none (.received 11) 72000 15 = .ok 0 ∧
    exercised order afterSupply receipts .customer .refuse none .undelivered 72000 15 = .ok 0 ∧
    exercised order afterSupply receipts .customer .refuse none (.received 11) 72000 15 = .ok 72000 ∧
    protection order special receipts .customer .suspend none 13 = .ok ⟨96000, .unnecessary⟩ ∧
    protection order special receipts .customer .refuse none 13 = .ok ⟨72000, .unnecessary⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def prepay : Terms := {afterSupply with deadline := fun side =>
  if side = .provider then .afterFullCounterperformance (.calendarDays 2 (by decide)) else fixed 5}

-- Счёт делает цену подлежащей оплате. Для судебного взыскания проверяется
-- также встречное исполнение самого поставщика.
private def invoiceDeadline : Deadline := .conditioned (.occurrence ⟨some 7, none⟩) .immediate
private def onBill : Terms := {afterSupply with deadline := fun side =>
  if side = .customer then invoiceDeadline else fixed 3}

example :
    let goods : Journal := [⟨.provider, 3, 10⟩]
    suit order onBill goods .provider 120000 6 = .ok .notYetDue ∧
    suit order onBill [] .provider 120000 7 = .ok .ownPerformanceMissing ∧
    suit order onBill goods .provider 120000 7 = .ok (.passes328 sale.payment) := ⟨rfl, rfl, rfl⟩

-- Требовать по суду всю предоплату на основании одного наступившего срока
-- по общему правилу нельзя. Добровольно передав всю партию, продавец вправе
-- взыскать цену. Допустимое специальное условие меняет первую проверку.
example :
    suit order prepay [] .provider 120000 6 = .ok .ownPerformanceMissing ∧
    suit order {prepay with courtWithoutOwnPerformance := fun i => i = .provider}
      [] .provider 120000 6 = .ok (.passes328 sale.payment) ∧
    suit order prepay [⟨.provider, 7, 10⟩] .provider 120000 7 = .ok (.passes328 sale.payment) ∧
    suit order prepay [] .customer 10 12 = .ok .notYetDue := ⟨rfl, rfl, rfl, rfl⟩

-- Два действительных платежа запускают срок поставки в момент достижения
-- всей предоплаты. Перестановка записей в журнале не меняет дату.
example :
    let cash : Journal := [⟨.customer, 8, 60000⟩, ⟨.customer, 5, 60000⟩]
    fullDay order cash .customer 7 = none ∧ fullDay order cash .customer 8 = some 8 ∧
    fullDay order cash.reverse .customer 8 = some 8 ∧
    suit order prepay cash .customer 10 9 = .ok .notYetDue ∧
    suit order prepay cash .customer 10 10 = .ok (.passes328 sale.delivery) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Заплачено 30 тыс. из 120 тыс. Непокрытые 90 тыс. соответствуют 7,5 приборам.
-- Нельзя молча округлить результат; для уведомления только о семи
-- целых приборах предел подтверждается без округления.
example :
    let cash : Journal := [⟨.customer, 5, 30000⟩]
    protection order prepay cash .provider .suspend none 6 = .error .indivisibleRemainder ∧
    exercised order prepay cash .provider .suspend none (.received 6) 7 6 = .ok 7 :=
  ⟨rfl, rfl⟩

private inductive ResearchAct where
  | research (projects : Nat) | pay (amount : Nat)
private def research : Exchange String ResearchAct :=
  ⟨"исполнитель", "заказчик", 1, 90000, by decide, by decide, .research, .pay⟩
private def risk : Forecast := ⟨.provider, 5, 1, none, 8, by decide, .received 7⟩
private def deliveryFailure : Terms := {afterSupply with deadline := fun _ => fixed 20}

-- В НИР погибло уникальное оборудование. Установлено, что до согласованной
-- даты заменить его невозможно. Разумный срок предупреждения установлен по делу.
example :
    protection research deliveryFailure [] .customer .refuse (some risk) 4 = .ok ⟨0, .unnecessary⟩ ∧
    protection research deliveryFailure [] .customer .refuse (some risk) 6 = .ok ⟨90000, .pending 8⟩ ∧
    exercised research deliveryFailure [] .customer .refuse (some risk) (.received 7) 90000 7 =
      .ok 90000 ∧
    exercised research deliveryFailure [] .customer .refuse (some {risk with warning := .undelivered})
      (.received 9) 90000 9 = .error .warningEffectUnresolved ∧
    protection research deliveryFailure [] .customer .suspend (some {risk with clearedOn := some 9}) 9 =
      .ok ⟨0, .unnecessary⟩ ∧
    exercised research deliveryFailure [] .customer .suspend (some {risk with clearedOn := some 9})
      (.received 7) 90000 21 = .ok 0 ∧
    protection research {deliveryFailure with relation := .creditorCooperation} [] .customer .refuse
      (some risk) 9 = .error .creditorDelayRules := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Доказанные убытки от нарушения и собственно исполнение имеют разные основания.
-- Оценку незначительности встречного недоисполнения делает суд.
example :
    let short : Journal := [⟨.customer, 10, 119900⟩]
    suit order afterSupply short .customer 10 13 = .ok .ownPerformanceMissing ∧
    suit order afterSupply short .customer 10 13 none ⟨true, true, some 100⟩ =
      .ok (.courtMayGrant sale.delivery 100) ∧
    lossClaim order .provider .lawfulExerciseAlone = none ∧
    lossClaim order .customer (.actionableBreach 7500) =
      some ⟨"поставщик", "покупатель", .perform (.pay 7500)⟩ := ⟨rfl, rfl, rfl, rfl⟩

end Obligations.ReciprocalExamples
