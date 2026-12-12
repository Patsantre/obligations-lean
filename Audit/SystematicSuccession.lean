import Obligations.Death
import Obligations.Liquidation
import Obligations.PublicAct
import Obligations.AssignedSetoff

namespace Obligations.Audit.SystematicSuccession

open Discharge
open ClaimTransfer.Statutory (Evidence)

private def t (day : Nat) : Surety.Moment := ⟨day, 0⟩
private def proven (day : Nat) := Evidence.decided true (t day)
private def absent := Evidence.decided false (t 1)
private def loan : Death.Key String := ⟨"заём", "возврат", "заёмщик", "кредитор"⟩
private def book : Book String String :=
  let ref := Damages.Ref.mk loan.contract loan.duty "просрочка" loan.debtor loan.creditor (t 5)
  {duties := [⟨{schedule := ⟨ref, t 1, 100, [⟨t 5, 100⟩], [], t 40⟩}, true⟩]}
private def event (party : String) : Death.Event String := ⟨"смерть", party, t 12, proven 12⟩

/-- Единственный наследник принимает весь долг. Стоимость наследства покрывает 100. -/
private def inheritedDebt (heir : String) := do
  let bond : Death.Bond String := ⟨loan, .debtor, absent, absent⟩
  let estate : Death.Estate String String := {identified := proven 15, heirs := [⟨heir, proven 15, some 500⟩]}
  let r ← (event loan.debtor).debtorBalance bond book estate "RUB" (t 20) (t 20) (fun _ n => n)
  return r.claims.map (fun (o : Obligation String Nat) => (o.debtor, o.creditor, o.content))

/-- Зеркальное направление: должник наследует целое требование к себе. -/
private def inheritedRight := (event loan.creditor).creditorClaims
  ⟨loan, .creditor, absent, absent⟩ book "RUB"
  [⟨"целиком", loan.debtor, .whole, proven 15⟩] true [] (t 20) (t 20) (fun _ n => n)

example : inheritedDebt "иной наследник" = .ok [("иной наследник", loan.creditor, .perform 100)] := rfl
example : inheritedRight = .ok [] := rfl
example : inheritedDebt loan.creditor = .error (.debt .scope) := rfl

/-- Близкий умершего получает требование о причитавшейся при жизни выплате.
Проверяем также случай, когда этот близкий сам обязан по выплате. -/
def health (applicant : String) :=
  let award : MaintenancePayments.Award String := {
    payer := "супруг", recipient := "потерпевшая", purpose := .injuryToLifeOrHealth, initialAmount := 100,
    first := {dueDay := 5, method := .specialStatute ⟨1, 1, by decide, by decide⟩},
    second := {dueDay := 35, method := .specialStatute ⟨1, 1, by decide, by decide⟩}, successive := by decide}
  let apps : List (Death.Applicant String) :=
    [⟨applicant, proven 14, absent, t 18, proven 18⟩]
  let rows : List (MaintenancePayments.Transfer String String) := []
  (event award.recipient).healthArrears award rows (t 134) (t 20) (t 20) apps

example : health "дочь" = .ok (.claim "дочь" 100) := rfl

/-- Судебное распределение оставшегося требования после ликвидации.
Пример нужен для сравнения уровня детализации книги и модели. -/
private def liquidationPosition (distributed : Bool) := do
  let key : Liquidation.Key String := ⟨"поставка", "цена", "заказчик", "общество"⟩
  let r : Liquidation.Registry String :=
    ⟨key.creditor, "ликвидация", t 12, .liquidation, proven 12, proven 12⟩
  let p : ClaimTransfer.Principal String := {
    contract := key.contract, dueDay := 4, chain := {base := {
      claim := ⟨key.duty, key.debtor, key.creditor, .money "рубль", 100, true, .ordinary⟩,
      opening := t 1, completeThrough := t 40,
      proposal := {
        id := "несостоявшаяся уступка",
        move := ⟨key.duty, key.debtor, key.creditor, "банк", t 8⟩,
        route := .agreement false false}}}}
  let procedure : Liquidation.Procedure String := {
    target := key, applicant := "участник", standing := proven 13, filed := t 13, fileBy := t 1838,
    resources := proven 14, distributable := proven 14, appointed := some ("управляющий", t 14, proven 14),
    allocated := some ("участник", t 18, proven 18)}
  let result ← r.creditors p (if distributed then some procedure else none) [] (t 20) (t 20)
  return (result.claims.map (fun (o : Obligation String Nat) => (o.debtor, o.creditor, o.content)), result.undistributed)

example : liquidationPosition false = .ok ([], 100) := rfl
example : liquidationPosition true = .ok ([("заказчик", "участник", .perform 100)], 0) := rfl

/-- Один долг 100, два принявших наследника. Единственная перемена между
контрольной парой и проверяемой — совпадение первого лица с кредитором. -/
private def twoHeirs (first : String) (firstCap secondCap : Nat) := do
  let estate : Death.Estate String String := {
    identified := proven 15,
    heirs := [⟨first, proven 15, some firstCap⟩, ⟨"второй", proven 15, some secondCap⟩]}
  let r ← (event loan.debtor).debtorBalance ⟨loan, .debtor, absent, absent⟩
    book estate "RUB" (t 20) (t 20) (fun _ n => n)
  return (r.recoverable, r.claims.map (fun (o : Obligation String Nat) => (o.debtor, o.content)))

example : twoHeirs "первый" 150 150 =
    .ok (some 100, [("первый", .perform 100), ("второй", .perform 100)]) := rfl
example : twoHeirs "первый" 20 30 =
    .ok (some 50, [("первый", .perform 20), ("второй", .perform 30)]) := rfl
example : twoHeirs loan.creditor 150 150 = .error (.debt .scope) := rfl
example : twoHeirs loan.creditor 20 30 = .error (.debt .scope) := rfl

/-- Поставка 100 единиц. Публичный запрет действует с 10-го до 15-го дня.
Обе нормативные оценки относятся к одному срезу, меняется доступная к
дате оценки информация о своевременном отказе получателя. -/
private def afterLifting (cut asOf : Nat) (refusedOn : Option Nat) := do
  let key : PublicAct.Key String := ⟨"экспорт", "отгрузка", "продавец", "покупатель"⟩
  let ref := Damages.Ref.mk key.contract key.duty "просрочка" key.debtor key.creditor (t 5)
  let shipment : Book String String :=
    {duties := [⟨{schedule := ⟨ref, t 1, 100, [⟨t 5, 100⟩], [], t 40⟩}, true⟩]}
  let id := "запрет экспорта"
  let refusal := refusedOn.map (fun day => PublicAct.Refusal.mk id key.creditor key.debtor
    (t day) (.received day) 0 (t 15) (t 19) (proven day))
  let ban : PublicAct.Ban String := {
    id, issuer := ⟨.state, "орган", "РФ"⟩, target := key, issued := t 9, starts := t 10,
    binding := proven 10, prevents := proven 10, legalAlternative := absent, causedByDebtorWrong := absent,
    lift := some ⟨.repealed, t 15, proven 15⟩, refusal, agreementExcludesRevival := absent,
    natureExcludesRevival := absent}
  let r ← PublicAct.project shipment [ban] (t cut) (t asOf)
  let units ← r.legal.remaining key r.cut r.asOf
  return (r.assessments.lookup id, units)

example : afterLifting 16 16 (some 18) = .ok (some .restored, 100) := rfl
example : afterLifting 16 20 (some 18) = .ok (some .creditorRefused, 0) := rfl
example : afterLifting 18 18 (some 18) = .ok (some .creditorRefused, 0) := rfl
example : afterLifting 16 20 none = .ok (some .restored, 100) := rfl
example : afterLifting 16 25 (some 21) = .ok (some .restored, 100) := rfl

/-- Вторая уступка сначала фонду, затем банку. Денежная единица примера — тысяча рублей. Сравниваются
две трактовки для одних фактов, а также срок до первого уведомления. -/
private def secondAssignment (reading : AssignedSetoff.Reading) (maturity : Nat) (addressee : String) := do
  let sell : ClaimTransfer.Proposal String String := {
    id := "первая", move := ⟨"цена", "заказчик", "подрядчик", "фонд", t 6⟩, route := .agreement true true}
  let resale := {sell with id := "вторая", move := {sell.move with
    fromParty := "фонд", toParty := "банк", effective := t 13}}
  let notice : ClaimTransfer.Notice String String := {
    deal := sell.id, right := sell.move.right, sender := "подрядчик", addressedTo := "заказчик",
    namedCreditor := "фонд", identifiesScope := true, form := .signedPaper, sent := t 7, delivery := .received (t 10)}
  let base : ClaimTransfer.File String String Setoff.Subject := {
      claim := ⟨"цена", "заказчик", "подрядчик", .money "рубль", 120, true, .ordinary⟩,
      opening := t 1, completeThrough := t 40, proposal := sell, scope := {principal := .amount 75},
      notices := [notice]}
  let title : AssignedSetoff.Case String := {
    contract := "подряд", dueDay := 4, chain := {base, subsequent := [⟨resale, none⟩]}}
  let counter : Security.Installments String String :=
    ⟨"возврат", "подрядчик", "заказчик", 3, 60, [⟨maturity,60⟩], by simp, []⟩
  let active := Setoff.Claim.ofInstallments "аванс" "рубль" counter
  let history : Book String String :=
    {duties := [⟨{schedule := Delay.Schedule.ofInstallments "аванс" "просрочка" counter 13 (t 40)}, true⟩]}
  let statement : Setoff.Notice String := {
    id := "заявление", declarant := "заказчик", recipient := addressee, delivery := .received 14,
    active, passive := title.price}
  let some r ← AssignedSetoff.assess title history ⟨"основание", active.target, t 3, true⟩ statement reading
    | return none
  return some (r.retained, r.holderRemaining, r.applied)

private theorem ok_of_toOption {r : Except ε α} {value : α}
    (h : r.toOption = some value) : r = .ok value := by
  cases r <;> simp_all [Except.toOption]

example : secondAssignment .plenum54 12 "банк" = .ok (some (45, 15, 60)) := by
  apply ok_of_toOption
  native_decide
example : secondAssignment .sarbash2016 12 "банк" = .ok (some (45, 75, 0)) := by
  apply ok_of_toOption
  native_decide
example : secondAssignment .sarbash2016 8 "банк" = .ok (some (45, 15, 60)) := by
  apply ok_of_toOption
  native_decide
example : secondAssignment .sarbash2016 8 "фонд" = .ok (some (45, 75, 0)) := by
  apply ok_of_toOption
  native_decide

end Obligations.Audit.SystematicSuccession
