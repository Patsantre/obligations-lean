import Obligations.PenaltyJudgment

namespace Obligations.PenaltyExamples
open Security Penalty

private def rent : Installments Nat String :=
  ⟨1,"арендатор","арендодатель",1,120000,[⟨10,120000⟩],by decide,[⟨13,40000⟩,⟨16,80000⟩]⟩
private def leaseClause : Clause Nat :=
  ⟨1,.signedDocument,true,true,true,false,{dailyBps := 100}⟩
private def leaseDelay (responsibility : Nat → Liability := fun _ => .liable) : Incident Nat String :=
  installmentDelay rent responsibility
private def episode : Period := ⟨10,none⟩
private def interest (day : Nat) := (leaseDelay).accrued none (some leaseClause) episode day

-- 1 % в день — условие примера Сарбаша. Каждый частичный платёж меняет
-- базу со следующего дня. После закрытия основного долга начисленное сохраняется.
example :
    interest 10 = .ok (some ⟨.contract,0⟩) ∧ interest 13 = .ok (some ⟨.contract,3600⟩) ∧
    interest 14 = .ok (some ⟨.contract,4400⟩) ∧ interest 16 = .ok (some ⟨.contract,6000⟩) ∧
    interest 17 = .ok (some ⟨.contract,6000⟩) ∧ (rent.position 16).claim id = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example :
    let fine := {leaseClause with tariff := {fine := 500}}
    let both := {leaseClause with tariff := {fine := 500, dailyBps := 100}}
    (leaseDelay).accrued none (some fine) episode 16 = .ok (some ⟨.contract,500⟩) ∧
    (leaseDelay).accrued none (some both) episode 16 = .ok (some ⟨.contract,6500⟩) ∧
    (leaseDelay).accrued none (some {leaseClause with form := .oral}) episode 16 = .ok none ∧
    (leaseDelay).accrued none (some {leaseClause with debtId := 2}) episode 16 = .ok none :=
  ⟨rfl,rfl,rfl,rfl⟩

-- Если установлены лишь отсутствие вины частного заёмщика или непреодолимая
-- сила для предпринимателя, расчёт учитывает их в соответствующие дни.
example :
    liability .fault true false false = .excused ∧
    liability .businessDefault true false false = .liable ∧
    liability .businessDefault false true false = .excused ∧
    ((leaseDelay fun day => if day = 14 then .unknown else .liable).accrued
      none (some leaseClause) episode 16) = .error .liabilityUnresolved ∧
    ((leaseDelay fun _ => .excused).accrued none (some leaseClause) episode 16) =
      .ok (some ⟨.contract,0⟩) := ⟨rfl,rfl,rfl,rfl,rfl⟩

-- Действующая ст. 97 УЖТ: провозная плата 10 000 ₽, груз в этом примере
-- просрочен на заранее установленные полные сутки, основания освобождения
-- отсутствуют. При отсутствии договорного повышения результат от его
-- допустимости не зависит.
private def freight : Incident Nat String :=
  ⟨5,"перевозчик","грузополучатель",.contract,fun _ => some 10000,fun _ => .liable⟩
private def rail (increaseAllowed : Bool) : Statutory := ⟨{dailyBps := 600, totalCap := some 5000}, increaseAllowed⟩
example (permitted : Bool) :
    freight.accrued (some (rail permitted)) none ⟨1,none⟩ 8 = .ok (some ⟨.statute,4800⟩) ∧
    freight.accrued (some (rail permitted)) none ⟨1,none⟩ 9 = .ok (some ⟨.statute,5000⟩) := by
  cases permitted <;> exact ⟨rfl,rfl⟩

-- Сравнение двух тарифов для одного нарушения. Здесь размеры учебные.
example :
    let law : Statutory := ⟨{dailyBps := 50},true⟩
    let less := {leaseClause with tariff := {dailyBps := 20}}
    let crossed := {leaseClause with tariff := {dailyBps := 100, totalCap := some 1000}}
    select 1 .contract (some law) (some less) = .ok (some ⟨.statute,law.tariff⟩) ∧
    select 1 .contract (some law) (some leaseClause) = .ok (some ⟨.increasedStatute,leaseClause.tariff⟩) ∧
    select 1 .contract (some {law with increaseAllowed := false}) (some leaseClause) =
      .ok (some ⟨.statute,law.tariff⟩) ∧
    select 1 .contract (some law) (some crossed) = .error .incomparableTariffs :=
  ⟨rfl,rfl,rfl,rfl⟩

private def business : Findings :=
  {debtor := .business, motion := .reasonedFirstInstance, clearlyDisproportionate := true,
   exceptionalCase := true, unjustifiedBenefitProved := true}
private def privateDebtor : Findings :=
  {debtor := .other, courtRaisedAndDiscussed := true, clearlyDisproportionate := true}

example :
    ({business with motion := .none, courtRaisedAndDiscussed := true}).review .contract = .noGround ∧
    ({business with motion := .firstRaisedOnOrdinaryAppeal}).review .contract = .noGround ∧
    ({business with unjustifiedBenefitProved := false}).review .contract = .noGround ∧
    ({business with unjustifiedBenefitProved := false}).review .statute = .mayReduce ∧
    privateDebtor.review .contract = .mayReduce ∧
    ({privateDebtor with history := .transferredVoluntarily}).review .contract = .noGround ∧
    ({privateDebtor with history := .involuntaryTransferProved}).review .contract = .mayReduce :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- В день 14 установлена просрочка кредитора. За иное его поведение суд
-- отдельно применил ст. 404. Затем проверяется снижение по ст. 333.
private def responsible (day : Nat) := liability .businessDefault false false (day = 14)
private def established := (leaseDelay responsible).accrued none (some leaseClause) episode 16
private def adjudicated : Except ReviewIssue Decision := do
  let .ok (some due) := established | throw .invalidAward
  decideAmount due (some ⟨true,4800⟩) business (some 3000)

example :
    established = .ok (some ⟨.contract,5200⟩) ∧
    adjudicated = .ok ⟨5200,4800,3000⟩ ∧
    adjudicated.map (fun d => d.compensation .offset 7500) = .ok ⟨3000,4500⟩ ∧
    adjudicated.map (fun d => (d.compensation .offset 7500).claim (leaseDelay responsible) id 2000) =
      .ok (some ⟨"арендатор","арендодатель",.perform 5500⟩) ∧
    decideAmount ⟨.contract,5200⟩ none business none = .error .decisionRequired :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- Неизвестность одного дня не препятствует выводу, если ранее уже исчерпан
-- общий предел. Дроби копейки сохраняются до сложения дневных начислений.
example :
    let c := {leaseClause with tariff := {dailyBps := 100, totalCap := some 2000}}
    let uncertain := leaseDelay (fun day => if day = 14 then .unknown else .liable)
    let small : Incident Nat String := ⟨1, "Д", "К", .contract, fun _ => some 50, fun _ => .liable⟩
    uncertain.accrued none (some c) episode 16 = .ok (some ⟨.contract,2000⟩) ∧
    small.accrued none (some leaseClause) ⟨1,none⟩ 1 = .error .roundingNeeded ∧
    small.accrued none (some leaseClause) ⟨1,none⟩ 2 = .ok (some ⟨.contract,1⟩) := ⟨rfl,rfl,rfl⟩

-- Разовый фиксированный штраф за непредоставленный отчёт. Денежного долга
-- у исполнителя нет, стоимость отчёта не требуется для расчёта.
example :
    let report : Incident Nat String := ⟨1, "исполнитель", "заказчик", .contract,
      fun day => if day = 3 then some 0 else none, fun _ => .liable⟩
    let agreed := {leaseClause with tariff := {fine := 500}}
    report.accrued none (some agreed) ⟨1,none⟩ 2 = .ok (some ⟨.contract,0⟩) ∧
    report.accrued none (some agreed) ⟨1,none⟩ 5 = .ok (some ⟨.contract,500⟩) := ⟨rfl,rfl⟩

end Obligations.PenaltyExamples
