import Obligations.PublicAct
import Obligations.DelayMoney

namespace Obligations.PublicActExamples
open Discharge PublicAct
open ClaimTransfer.Statutory (Evidence)
private def t (day : Nat) (order := 0) : Surety.Moment := ⟨day,order⟩
private def yes := Evidence.decided true (t 1)
private def no := Evidence.decided false (t 1)
private def goods : Key String := ⟨"экспорт","отгрузка","поставщик","покупатель"⟩
private def duty (paid : List Delay.Entry) : Duty String String :=
  let ref := Damages.Ref.mk goods.contract goods.duty "просрочка" goods.debtor goods.creditor (t 9)
  ⟨{schedule := ⟨ref,t 1,10,[⟨t 9,10⟩],paid,t 40⟩},true⟩
private def b : Book String String := {duties := [duty [⟨t 8,2⟩,⟨t 12,3⟩,⟨t 17,2⟩]]}
private def embargo : Ban String := {
  id := "ограничение вывоза",issuer := ⟨.state,"орган экспортного контроля","Российская Федерация"⟩,
  target := goods,extent := .part ⟨2,6⟩,issued := t 7,starts := t 10,binding := yes,
  prevents := yes,legalAlternative := no,causedByDebtorWrong := no,
  lift := some ⟨.invalidated,t 15,yes⟩,agreementExcludesRevival := no,natureExcludesRevival := no}
private def balance (acts : List (Ban String)) (day : Nat) (base := b) := do
  let r ← project base acts (t day) (t 30)
  let legal ← r.legal.remaining goods r.cut r.asOf
  let available ← r.performance.remaining goods r.cut r.asOf
  return (legal,available,r.assessments.lookup embargo.id)

-- До запрета уже переданы две вещи. Запрет охватывает следующие четыре,
-- оставшиеся четыре единицы можно поставить. Из них три переданы на 12-й день.
example : balance [embargo] 9 = .ok (8,8,some .unaffected) ∧
    balance [embargo] 10 = .ok (4,4,some .extinguished) ∧
    balance [embargo] 12 = .ok (1,1,some .extinguished) ∧
    balance [embargo,embargo] 15 = .ok (5,5,some .restored) ∧
    balance [embargo] 17 = .ok (3,3,some .restored) := by
  repeat' first | apply And.intro | rfl

-- Один поздний срез имеет всю историю, включая распределение общих отгрузок
-- по единицам и отсутствие просрочки в период самого запрета.
private def timeline := do
  let r ← project b [embargo] (t 20) (t 30)
  let h ← r.performance.history goods r.cut r.asOf
  let past ← h.position ⟨2,6⟩ (t 12) r.asOf
  let lifted ← h.position ⟨2,6⟩ (t 15) r.asOf
  let unpaid ← h.openParts h.whole (t 17) r.asOf
  let receipt ← r.legal.performanceCredits goods .whole (t 20) r.asOf
  return (past.debtorDelay.certain,lifted.outstanding,unpaid,receipt.foldl (fun n (e : Delay.Entry) => n+e.amount) 0)
example : timeline = .ok (0,4,[⟨4,6⟩,⟨9,10⟩],7) := rfl

private def refusal (day : Nat) : Refusal String :=
  ⟨embargo.id,goods.creditor,goods.debtor,t day,.received day,10,t 15,t 18 24,yes⟩
private def rejected := {embargo with refusal := some (refusal 16)}
private def continuing := {embargo with lift := none}
example : balance [rejected] 17 = .ok (0,0,some .creditorRefused) ∧
    balance [{embargo with refusal := some (refusal 19)}] 17 = .ok (3,3,some .restored) ∧
    balance [{embargo with agreementExcludesRevival := yes}] 17 = .ok (0,0,some .excludedByTermsOrNature) ∧
    balance [{embargo with natureExcludesRevival := yes}] 17 = .ok (0,0,some .excludedByTermsOrNature) ∧
    balance [continuing] 17 = .ok (0,0,some .extinguished) ∧
    balance [{embargo with legalAlternative := yes}] 12 = .ok (5,5,some .unaffected) := by
  repeat' first | apply And.intro | rfl

-- Лишение лицензии вызвано установленным нарушением самого должника.
private def license := {embargo with causedByDebtorWrong := yes,extent := .whole}
private def emptyBook : Book String String := {duties := [duty []]}
example : balance [license] 12 emptyBook = .ok (10,0,some .retainedForWrongdoing) ∧
    balance [license] 16 emptyBook = .ok (10,10,some .prohibitionLifted) ∧
    balance [{license with causedByDebtorWrong := .pending}] 12 emptyBook = .error (.factNeeded embargo.id) := by
  repeat' first | apply And.intro | rfl

-- Два запрета пересекаются. Отмена одного из них открывает только
-- разрешённую вторым часть. Предварительная оплата здесь не моделируется.
private def municipal : Ban String := {embargo with
  id := "муниципальный акт",issuer := ⟨.municipal,"администрация","муниципальное образование"⟩,
  starts := t 11,extent := .part ⟨4,8⟩,lift := some ⟨.repealed,t 19,yes⟩}
private def available (acts : List (Ban String)) (day : Nat) := do
  let r ← project emptyBook acts (t day) (t 30)
  r.performance.remaining goods r.cut r.asOf
example : available [embargo,municipal] 12 = .ok 4 ∧ available [municipal,embargo] 16 = .ok 6 ∧
    available [embargo,municipal] 19 = .ok 10 ∧
    available [embargo,{embargo with starts := t 12}] 16 = .error (.conflictingEntry embargo.id) := by
  repeat' first | apply And.intro | rfl

-- Ответчик по убыткам поставщика — то публично-правовое образование,
-- чей орган принял незаконный акт. Ранее возмещённая сумма учтена.
private def publicFile (respondent : String) : Damages.File String String :=
  let ref := Damages.Ref.mk goods.contract goods.duty embargo.id respondent goods.debtor embargo.starts
  {ref,market := ⟨"Москва","рубль",none,none,none,none,[]⟩,completeThrough := t 40,
   heads := [⟨"расходы на хранение",t 14,yes,.actual (.established 25000 (t 15))⟩],
   receipts := [⟨ref,"частичная выплата","рубль",t 18,t 18,.paidDamages,5000⟩]}
private def publicDamages (illegal : Evidence) (respondent := embargo.issuer.entity) := do
  let award ← embargo.treasuryAward b goods.debtor illegal (publicFile respondent) (t 20) (t 30) (fun _ n => n)
  return award.damagesDuty
example : publicDamages yes = .ok (some ⟨embargo.issuer.entity,goods.debtor,.perform 20000⟩) ∧
    publicDamages no = .ok none ∧ publicDamages .pending = .error (.factNeeded embargo.id) ∧
    publicDamages yes embargo.issuer.organ = .error .scope := by
  repeat' first | apply And.intro | rfl

-- Датированные отгрузки во время запрета должны относиться к разрешённым
-- единицам. Конфликтующие данные и неопределимый порядок требуют уточнения.
private def wrong : Record String String := ⟨goods,"накладная",t 12,.part ⟨2,3⟩,yes,.performance yes yes⟩
example : balance [embargo] 17 {emptyBook with records := [wrong]} = .error (.conflictingEntry wrong.id) ∧
    balance [embargo] 17 {duties := [duty [⟨t 10,3⟩]]} = .error .chronology := ⟨rfl,rfl⟩

end Obligations.PublicActExamples
