import Obligations.Discharge
import Obligations.GuaranteePresentation
import Obligations.Deposit
import Obligations.Penalty

/-! Проверки исправлений по результатам аудита реализации 91d6d71.
Теоремы фиксируют ответы публичных функций на конкретных фактах. -/
namespace Obligations.Audit.BookModel

private def day (n : Nat) (order := 0) : Surety.Moment := ⟨n, order⟩

section
open Penalty

private def incident : Incident String String := {
  debtId := "цена", debtor := "покупатель", creditor := "продавец", basis := .contract
  breachOn := fun d => if d = 1 then some 0 else none, responsibleOn := fun _ => .liable
}

private def clause (cap : Option Nat) : Clause String := {
  debtId := "цена", form := .signedDocument, agreedForThisBreach := true
  tariff := { fine := 120, totalCap := cap }
}

private def fine (law : Option Statutory) (cap : Option Nat) :=
  incident.accrued law (some (clause cap)) { firstDay := 1 } 2

/-- При нулевой дневной ставке потолок 200 не может изменить разовый штраф 120. -/
theorem redundantCapPreservesStatutoryFine :
    let law := some (Statutory.mk { fine := 100 } true)
    fine none none = .ok (some ⟨.contract, 120⟩) ∧
    fine none (some 200) = .ok (some ⟨.contract, 120⟩) ∧
    fine law none = .ok (some ⟨.increasedStatute, 120⟩) ∧
    fine law (some 200) = .ok (some ⟨.increasedStatute, 120⟩) ∧
    fine law (some 110) = .ok (some ⟨.increasedStatute, 110⟩) ∧
    fine law (some 90) = .ok (some ⟨.statute, 100⟩) := by
  repeat' first | apply And.intro | rfl
/-- При дробной точке насыщения нужны обе соседние целые базы. -/
example :
    let a : Tariff := { dailyBps := 30000, totalCap := some 4 }
    let b : Tariff := { fine := 1, dailyBps := 15000 }
    let c : Tariff := { dailyBps := 40000, totalCap := some 7 }
    let d : Tariff := { fine := 2, dailyBps := 20000 }
    a.boundedBy b = false ∧ c.boundedBy d = false ∧
    a.boundedBy {b with fine := 2} = true := by
  repeat' first | apply And.intro | rfl
end

section
open IndependentGuarantee IndependentGuarantee.Presentation

private def mainLetter : Packet String String := {
  guarantee := "гарантия", demand := "требование", fromParty := "покупатель", toParty := "банк"
  channel := .post, sent := day 1, delivery := .received (day 1)
}

private def copy (sent : Nat) (delivery : Delivery) : Packet String String :=
  { mainLetter with sent := day sent, delivery, annexes := [⟨"акт", .copy, some true, []⟩] }

private def inspect (copies : List (Packet String String)) (form := Form.signedPaper) :=
  let request : Filing String String := {
    main := mainLetter, form, subject := .money "RUB", requested := 100, ground := "непоставка"
    bodyStates := ["непоставка"], additions := copies
  }
  request.inspect { required := [⟨"акт", none⟩], supplements := .linked } (.endOfDay 20)

/-- Одно и то же приложение пришло на восьмой день. Даже если письмо,
отправленное на двенадцатый день, дошло, оно не могло прийти раньше. -/
theorem copyOrderPreservesProofOfArrival :
    let lost := copy 2 .notDelivered
    let later := copy 12 .unproved
    let received := copy 6 (.received (day 8))
    inspect [received] = .ok (.assembled ⟨day 6, .atTime (day 8)⟩) ∧
    inspect [lost, later, received] = .ok (.assembled ⟨day 2, .atTime (day 8)⟩) ∧
    inspect [received, lost, later] = .ok (.assembled ⟨day 2, .atTime (day 8)⟩) ∧
    inspect [later, lost, received] = inspect [received, lost, later] ∧
    inspect [received, later, lost] = inspect [received, lost, later] ∧
    inspect [lost, received, later] = inspect [received, lost, later] ∧
    inspect [lost, copy 5 .unproved, received] = .ok (.assembled ⟨day 2, .unknown⟩) ∧
    inspect [later, received, lost] = .ok (.assembled ⟨day 2, .atTime (day 8)⟩) ∧
    inspect [received] .oral = .ok (.defective .writing) := by
  repeat' first | apply And.intro | rfl
end

section
open Discharge

private def price : Duty String String :=
  let debt : Security.Installments String String :=
    ⟨"цена", "покупатель", "продавец", 1, 100, [⟨5, 100⟩], by decide, [⟨7, 30⟩]⟩
  ⟨{ schedule := Delay.Schedule.ofInstallments "договор" "просрочка" debt 6 (day 15) }, true⟩

private def rejectedWire (order : Nat) : Record String String :=
  let no := ClaimTransfer.Statutory.Evidence.decided false (day 8)
  ⟨price.target, "отклонённый перевод", day 7 order, .part ⟨30, 50⟩, no, .performance no no⟩

private def balance (rows : List (Record String String)) (proofs : List (Proof String String) := []) :=
  let ledger : Book String String := { duties := [price], records := rows, proofs }
  ledger.remaining price.target (day 9) (day 10)

/-- Независимый платёж 30 уже проведён. Вторая операция на 20
заведомо не состоялась и относится к другой части долга. -/
theorem failedPaymentPreservesBalance :
    balance [] = .ok 70 ∧
    balance [rejectedWire 23] = .ok 70 ∧
    balance [rejectedWire 24] = .ok 70 ∧
    balance [rejectedWire 24] [⟨price.target, "отклонённый перевод", "расписка", .receipt,
      day 7 24, day 8, ⟨30, 50⟩, .decided true (day 8)⟩] = .error (.conflictingEntry "расписка") := by
  repeat' first | apply And.intro | rfl
end

section
open Deposit

private def basis : Basis := .legal {
  cannotPerformBecauseOfFactsBelow := true, creditorAndAuthorizedRecipientAbsentAtPlace := true
}

private def income (edition : Edition) (venue : Venue) (reading := IncomeReading.legalRule) : Option (Option (Payee × Nat)) := do
  let entry ← lodge edition .money venue basis 1 100
  let asked ← (entry.step 2 .creditorAsks).toOption
  let paid ← (asked.step 3 .payCreditor).toOption
  return paid.incomePaidTo 4 7 reading

private def refundRequest (edition : Edition) : Option (Except Issue Nat) := do
  let entry ← lodge edition .money .notary basis 1 100
  let asked ← (entry.step 2 .creditorAsks).toOption
  return do
    let wanted ← asked.step 3 .debtorAsks
    let returned ← wanted.step 4 .refundDebtor
    return returned.credited 4

/-- В обоих случаях кредитор получил номинал. Внешний some подтверждает,
что внесение, обращение и выдача в соответствующем месте состоялись. -/
theorem bookIncomeAndReturn :
    income .book2016 .notary = some none ∧
    income .book2016 (.court true) = some none ∧
    income .book2016 .notary .sarbashProposal = some (some (.creditor, 7)) ∧
    income .book2016 (.court true) .sarbashProposal = some (some (.creditor, 7)) ∧
    income .sinceJune2018 .notary = some (some (.creditor, 7)) ∧
    income .sinceJune2018 (.court true) = some none ∧
    refundRequest .book2016 = some (.ok 0) ∧
    refundRequest .sinceJune2018 = some (.error .creditorHasApplied) := by
  repeat' first | apply And.intro | rfl
end
end Obligations.Audit.BookModel
