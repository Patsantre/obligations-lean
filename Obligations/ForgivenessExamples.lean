import Obligations.Forgiveness
import Obligations.Novation

namespace Obligations.ForgivenessExamples
open Discharge Forgiveness
open ClaimTransfer.Statutory (Evidence)
private def t (day : Nat) (order := 0) : Surety.Moment := ⟨day,order⟩
private def yes := Evidence.decided true (t 1)
private def no := Evidence.decided false (t 1)
private def price : Key String := ⟨"поставка","цена","покупатель","поставщик"⟩
private def fine : Key String := {price with duty := "штраф"}
private def interest : Key String := {price with duty := "проценты за пользование"}
private def costs : Key String := {price with duty := "издержки"}
private def other : Key String := {price with contract := "другая поставка"}
private def duty (k : Key String) (qty : Nat) (payments : List Delay.Entry := []) : Duty String String :=
  let ref := Damages.Ref.mk k.contract k.duty "просрочка" k.debtor k.creditor (t 21)
  ⟨{schedule := ⟨ref,t 1,qty,[⟨t 21,qty⟩],payments,t 40⟩},true⟩
private def base : Book String String := {duties := [duty price 100000,duty fine 12000,duty other 25000]}
private def notice : Notice String := {
  sent := t 8,delivery := .received 10,order := 5,receivedAsStated := yes,
  replyUntil := t 15 24,checkedThrough := t 40}
private def release : Release String := {
  id := "освобождение по поставке",main := price,accessories := [fine],formation := .byNotice notice,
  creditorAssented := yes,otherwiseValid := yes,thirdPartyRightsIntact := yes,
  donativeIntent := no,giftPermitted := no}
private def objection (day : Nat) : Objection String :=
  ⟨release.id,price.debtor,price.creditor,t day 7,.decided true (t day 7)⟩
private def withNotice (n : Notice String) := {release with formation := .byNotice n}
private def readAt (a : Release String) (b : Book String String) (cut seen : Surety.Moment) := do
  let r ← a.apply b cut seen
  let principal ← r.book.remaining price cut seen
  let penalty ← r.book.remaining fine cut seen
  return (r.status,r.effective,principal,penalty)

-- Установленный для примера срок истекает вечером 15-го дня.
private def disputed := withNotice {notice with objections := [objection 13]}
example : readAt release base (t 10 4) (t 12) = .ok (.notYetEffective,none,100000,12000) ∧
    readAt disputed base (t 10 5) (t 12) = .ok (.presumed,some (t 10 5),0,0) ∧
    readAt disputed base (t 10 5) (t 14) = .ok (.objected,none,100000,12000) ∧
    readAt release base (t 10 5) (t 20) = .ok (.confirmed,some (t 10 5),0,0) ∧
    readAt (withNotice {notice with objections := [objection 16]}) base (t 16 24) (t 20) =
      .ok (.confirmed,some (t 10 5),0,0) ∧
    readAt (withNotice {notice with delivery := .undelivered}) base (t 20) (t 20) =
      .ok (.notYetEffective,none,100000,12000) := by
  repeat' first | apply And.intro | rfl

private def incompleteNotice := withNotice {notice with checkedThrough := t 12}
private def uncertainNotice := withNotice {notice with objections := [{objection 13 with dispatched := .pending}]}
private def misdirected := withNotice {notice with
  delivery := .deemedDelivered 10,
  objections := [{objection 13 with addressedTo := "чужой кредитор"}]}
example : readAt incompleteNotice base (t 10 5) (t 14) = .error .incomplete ∧
    readAt uncertainNotice base (t 10 5) (t 14) = .error (.factNeeded release.id) ∧
    readAt misdirected base (t 10 5) (t 20) = .ok (.confirmed,some (t 10 5),0,0) := by
  repeat' first | apply And.intro | rfl

private def signed := {release with formation := .signed (t 10) yes}
private def conditional := {signed with
  coverage := .named [⟨fine,.whole,none⟩],conditionalOnPayment := some (price,t 12 24)}
private def sale : Sale String String := ⟨price.creditor,price.debtor,"товар",100000⟩
private def transfer : BankPayment.Wire String String := ⟨"банк плательщика","банк поставщика","Москва",some 12,some 13⟩
private def banking (amount : Nat) (w := transfer) : Book String String := {base with
  records := (wireRecord w sale price.contract price.duty "платёж" 0 amount 8 yes).toList}

example : readAt conditional (banking 100000) (t 12 7) (t 20) = .ok (.conditionOpen,none,100000,12000) ∧
    readAt conditional (banking 100000) (t 12 8) (t 20) = .ok (.confirmed,some (t 12 8),0,0) ∧
    readAt conditional (banking 70000) (t 13) (t 20) = .ok (.conditionFailed,none,30000,12000) ∧
    readAt conditional (banking 100000 {transfer with payerBank := transfer.creditorBank}) (t 14) (t 20) =
      .ok (.conditionFailed,none,0,12000) := by
  repeat' first | apply And.intro | rfl

private def noncash : Record String String :=
  ⟨price,"прекращение по другому основанию",t 11,.whole,yes,.event (.contract "соглашение") yes⟩
example : readAt conditional {base with records := [noncash]} (t 13) (t 20) =
    .ok (.conditionFailed,none,0,12000) ∧
    readAt conditional {banking 100000 with records := noncash :: (banking 100000).records}
      (t 13) (t 20) = .ok (.conditionFailed,none,0,12000) := ⟨rfl,rfl⟩

-- Предметом прощения служит одно идентифицированное семейство требований.
-- Для немаркированной суммы используем ст. 319, как в главе 2.
private def priced : Book String String := {duties := [duty price 100000 [⟨t 8,20000⟩],
  duty costs 3000,duty interest 7000,duty fine 12000,duty other 25000]}
private def parts : MoneyParts String := {principal := price,costs := some costs,interest := some interest,sanction := some fine}
private def summary (amount : Nat) := do
  let a := {signed with accessories := [costs,interest,fine],coverage := .sum amount parts}
  let r ← a.apply priced (t 11) (t 20)
  [costs,interest,price,fine,other].mapM (fun k => r.book.remaining k (t 11) (t 20))
example : summary 25000 = .ok [0,0,65000,12000,25000] ∧
    summary 95000 = .ok [0,0,0,7000,25000] ∧ summary 110000 = .ok [0,0,0,0,25000] := ⟨rfl,rfl,rfl⟩

private def classification (a : Release String) := (a.apply base (t 12) (t 20)).map (·.status)
example : classification {signed with donativeIntent := yes} = .ok .ineffective ∧
    classification {signed with donativeIntent := yes,giftPermitted := yes} = .ok .confirmed ∧
    classification {signed with thirdPartyRightsIntact := no} = .ok .ineffective ∧
    classification {signed with thirdPartyRightsIntact := .pending} = .error (.factNeeded signed.id) ∧
    classification {signed with statement := .onlyWithdrawSuit} = .ok .noRelease ∧
    classification {signed with statement := .onlyLowerFutureRate} = .ok .noRelease ∧
    classification {signed with coverage := .named [⟨other,.whole,none⟩]} = .error .scope := by
  repeat' first | apply And.intro | rfl

-- У Сарбаша судья желает сохранить долг. Возражение препятствует прощению
-- независимо от того, подлежало ли предоставление взысканию к этому дню.
private def judge : Key String := ⟨"заём","возврат","судья","коммерсант"⟩
example : (do
    let reject : Objection String := ⟨release.id,judge.debtor,judge.creditor,t 12,yes⟩
    let a := {withNotice {notice with objections := [reject]} with main := judge,accessories := []}
    let r ← a.apply {duties := [duty judge 100000]} (t 13) (t 20)
    return (r.status,← r.book.remaining judge (t 13) (t 20))) = .ok (.objected,100000) := rfl

-- Из § 8: согласован новый предмет, а затем прощена возникшая обязанность
-- выполнить ремонт. Исходная денежная обязанность уже прекращена новацией.
private def repair : Key String := {price with duty := "ремонт"}
private def replacement : Novation.Deed String := {
  id := "соглашение о ремонте",signed := t 9,debtor := price.debtor,creditor := price.creditor,
  originals := [⟨price,⟨.money "рубль",.sale⟩,.whole⟩],
  replacement := ⟨repair,⟨.work "ремонт",.works⟩,1,false,t 22⟩,intent := .replace,
  debtorAssented := yes,creditorAssented := yes,form := yes,essentialTerms := yes,permittedByLawAndNature := yes}
private def afterNovation (n : Notice String) := do
  let newDebt ← replacement.apply base (t 16) (t 20)
  let a := {withNotice n with main := repair,accessories := []}
  let r ← a.apply newDebt.book (t 16) (t 20)
  return (← r.book.remaining price (t 16) (t 20),← r.book.remaining repair (t 16) (t 20))
example : afterNovation notice = .ok (0,0) ∧
    afterNovation {notice with objections := [objection 13]} = .ok (0,1) := ⟨rfl,rfl⟩

-- Два встречных долга прощены в одном соглашении. Ограничение по правам
-- третьих лиц у одной стороны затрагивает всю взаимозависимую сделку.
private def reverseDebt : Key String := ⟨"услуги","вознаграждение",price.creditor,price.debtor⟩
private def mutualBalance (clear : Evidence) := do
  let b := {base with duties := duty reverseDebt 40000 :: base.duties}
  let reverse := {signed with id := "вторая оговорка",main := reverseDebt,
                              accessories := [],thirdPartyRightsIntact := clear}
  let r ← mutualRelease "общее соглашение" signed reverse b (t 12) (t 20)
  return (← r.book.remaining price (t 12) (t 20),← r.book.remaining reverseDebt (t 12) (t 20))
example : mutualBalance yes = .ok (0,0) ∧ mutualBalance no = .ok (100000,40000) := ⟨rfl,rfl⟩

-- Платёж и безусловное прощение записаны с одной отметкой времени.
-- После уточнения порядка можно определить, какая сумма была прощена.
private def simultaneous := {signed with formation := .signed (t 12 8) yes}
example : readAt simultaneous (banking 100000) (t 13) (t 20) = .error .chronology := rfl

end Obligations.ForgivenessExamples
