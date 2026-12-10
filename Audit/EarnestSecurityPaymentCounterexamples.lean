import Obligations.EarnestSettlement
import Obligations.SecurityPayment

/-! Аудит версии 83009f8, Сарбаш, гл. 3, §§ 25–27.
Проверки исправлений через публичные расчёты задатка и обеспечительного платежа. -/
namespace Obligations.Audit.EarnestSecurityPayment

private def day (n : Nat) : Surety.Moment := ⟨n, 12⟩

section Earnest
open EarnestMoney Settlement

private def payment (payer recipient : String) (d amount : Nat) (kind := Posting.underClause) :
    Payment String String := ⟨"К", "RUB", payer, recipient, day d, amount, kind⟩

private def deposit (payer recipient : String) : File String String := {
  contract := "К", giver := payer, taker := recipient, cash := "RUB", purpose := .price
  evidence := {writing := some (day 1, .earnest)}
  payments := [("взнос", payment payer recipient 2 20)]
}

private def failure (who : String) : Incident String String :=
  ⟨"К", day 5, .nonperformance (some who)⟩
private def facts : Facts := {otherPerformanceStarted := some false}

private def qualification (f : File String String) :=
  (f.assess (day 4)).map fun q => (q.kind, q.evidenceOfConclusion)
private def settlement (f : File String String) (e : Incident String String) (now : Nat) := do
  let result ← closeContract f e facts (day now)
  return match result with
  | some (.settled a) => some (a.retainedAsSanction, a.capital.gross, a.sanction.gross, a.laterTransfers, a.laterPricePayments)
  | _ => none

/-- Внутреннее перемещение денег. Обе договорные роли ошибочно указывают
на одно лицо. Оно совпадает с ответственным и как получатель, и как плательщик. -/
theorem internalTransferCannotBeEarnest :
    let own := deposit "А" "А"
    let real := deposit "А" "Б"
    qualification own = .error .parties ∧
    settlement own (failure "А") 6 = .error (.source .parties) ∧
    qualification {real with payments := own.payments} = .ok (.noPayment, none) ∧
    qualification real = .ok (.earnest, some "К") ∧
    settlement real (failure "Б") 6 = .ok (some (0, 20, 20, 0, 0)) := by
  repeat' first | apply And.intro | rfl

private def sale : SaleRecord String String String := {
  id := "К", cash := "RUB", sale := ⟨"Б", "А", "станок", 100⟩, formed := some (day 1)
  delivered := none, schedule := [⟨10, 100⟩], priceMatches := by decide
}
private def withLatePayment (kind : Posting) : File String String :=
  let f := deposit "А" "Б"
  {f with payments := f.payments ++ [("поздний перевод", payment "А" "Б" 7 5 kind)]}
private def saleSettlement (f : File String String) (now : Nat) (incident := failure "Б") := do
  let result ← resolveSale f sale (some incident) facts (day now)
  return match result with
  | .closed (.settled a) => some (a.retainedAsSanction, a.capital.gross, a.sanction.gross, a.laterTransfers, a.laterPricePayments)
  | _ => none

/-- Ответственность продавца установлена на 5-й день. Покупатель перевёл
ещё 5 на 7-й день. Меняется исключительно назначение позднего перевода. -/
theorem latePriceTransferPreservesEarnestSettlement :
    let ended := {(failure "Б") with cause := .agreement}
    saleSettlement (withLatePayment .ordinaryPrice) 6 = .ok (some (0, 20, 20, 0, 0)) ∧
    saleSettlement (withLatePayment .ordinaryPrice) 8 = .ok (some (0, 20, 20, 0, 5)) ∧
    settlement (withLatePayment .ordinaryPrice) (failure "Б") 8 = .ok (some (0, 20, 20, 0, 5)) ∧
    saleSettlement (withLatePayment .underClause) 8 = .ok (some (0, 20, 20, 5, 0)) ∧
    saleSettlement (withLatePayment .ordinaryPrice) 6 ended = .ok (some (0, 20, 0, 0, 0)) ∧
    saleSettlement (withLatePayment .ordinaryPrice) 8 ended = .ok (some (0, 20, 0, 0, 5)) ∧
    settlement (withLatePayment .ordinaryPrice) ended 8 = .ok (some (0, 20, 0, 0, 5)) := by
  repeat' first | apply And.intro | rfl
/-- Неизвестный порядок внутри одной отметки времени требует уточнения. -/
theorem simultaneousPricePaymentNeedsOrder :
    let f := deposit "А" "Б"
    let same := {f with payments := f.payments ++ [("совпало", payment "А" "Б" 5 5 .ordinaryPrice)]}
    saleSettlement same 8 = .error .chronology ∧
    settlement same (failure "Б") 8 = .error .chronology := by
  exact ⟨rfl, rfl⟩
end Earnest

section SecurityFund
open SecurityPayment

private def terms : Terms String String := {
  id := "ОП", giver := "А", holder := "Б", asset := .money "RUB", starts := day 1, initial := 80
  rules := [{debt := "долг", condition := "условие"}]
}
private def row (key : String) (d : Nat) (event : Event String String) : Entry String String :=
  ⟨"ОП", key, day d, event⟩
private def funded (n : Nat) := row "взнос" 2 (.receipt ⟨"А", "Б", .money "RUB", n, .fund⟩)
private def account (f : File String String) (d : Nat) :=
  (f.atTime (day d)).map fun s => (s.closed, s.fund.held, s.fund.toReturn, s.fund.used)
private def loan : Security.Installments String String :=
  ⟨"долг", "А", "Б", 1, 100, [⟨6, 100⟩], by decide, []⟩
private def snapshot (d : Nat) := row ("срез " ++ toString d) d (.arises (.ofPosition (loan.position d) "RUB"))

/-- Обе выписки получены из одного и того же графика без платежей.
Условие зачёта наступит только на 7-й день. -/
theorem unmaturedBalanceKeepsFund :
    let early : File String String := ⟨terms, [funded 80, snapshot 3]⟩
    let later := [snapshot 6, row "условие" 7 (.fact "условие")]
    (loan.position 3).balance = 100 ∧ (loan.position 3).due = 0 ∧
    (loan.position 6).balance = 100 ∧ (loan.position 6).due = 100 ∧
    account early 3 = .ok (false, 80, 0, 0) ∧
    account {early with journal := early.journal ++ later} 7 = .ok (false, 0, 0, 80) ∧
    account ⟨terms, [funded 80] ++ later⟩ 7 = .ok (false, 0, 0, 80) := by
  repeat' first | apply And.intro | rfl

private def scheduledRelease (twoKeys : Bool) : File String String :=
  let second := if twoKeys then "второй этап" else "этап"
  let changes := [("этап", Change.releaseUpTo 20)]
  let perStage := if twoKeys then changes ++ [(second, Change.releaseUpTo 20)] else changes
  let t := {terms with initial := 100, calendar := [(day 3, "этап"), (day 4, second)], changes := perStage}
  ⟨t, [funded 100]⟩

/-- Два предусмотренных договором срока, один и тот же размер частичного
возврата. Повторная проводка о том же событии в примере отсутствует. -/
theorem eachCalendarReleaseCounts :
    account (scheduledRelease false) 3 = .ok (false, 80, 20, 0) ∧
    account (scheduledRelease true) 3 = .ok (false, 80, 20, 0) ∧
    account (scheduledRelease false) 4 = .ok (false, 60, 40, 0) ∧
    account (scheduledRelease true) 4 = .ok (false, 60, 40, 0) := by
  repeat' first | apply And.intro | rfl
private def balances (f : File String String) (d : Nat) :=
  (f.atTime (day d)).map fun s =>
    (s.debts.lookup "долг").map fun a => (a.remaining, a.outstanding, a.fromFund)

/-- Условие возникло до конца договорного срока. Когда созревает первый
взнос, погашается только он. Непогашенная часть займа сохраняет обеспечение. -/
theorem creditFollowsTheInstalments :
    let split : Security.Installments String String :=
      ⟨"долг", "А", "Б", 1, 100, [⟨6, 40⟩, ⟨8, 60⟩], by decide, []⟩
    let report := fun d => row (toString d) d (.arises (.ofPosition (split.position d) "RUB"))
    let t := {terms with firstOutside := some (day 5)}
    let journal := [funded 80, report 3, row "условие" 4 (.fact "условие"), report 6, report 8]
    let f : File String String := ⟨t, journal⟩
    balances f 5 = .ok (some (0, 100, 0)) ∧ account f 5 = .ok (false, 80, 0, 0) ∧
    balances f 6 = .ok (some (0, 60, 40)) ∧ account f 6 = .ok (false, 40, 0, 40) ∧
    balances f 8 = .ok (some (20, 20, 80)) := by
  repeat' first | apply And.intro | rfl

/-- Кредитор получил 20 по журналу. В новом срезе займа остаток также
уменьшился на 20. Возможны один платёж, два платежа или частичное совпадение. -/
theorem importedPaymentsCountOnce :
    let transfer := row "перевод" 7 (.receipt ⟨"А", "Б", .money "RUB", 20, .pay "долг"⟩)
    let paid := {loan with payments := [⟨7, 20⟩]}
    let updated := Debt.ofPosition (paid.position 8) "RUB"
    let f := fun event => (⟨terms, [funded 80, snapshot 6, transfer, row "новая выписка" 8 event]⟩ :
      File String String)
    balances (f (.arises updated)) 8 = .error .reconcilePayments ∧
    balances (f (.reconciledPosition updated 0)) 8 = .ok (some (60, 60, 0)) ∧
    balances (f (.reconciledPosition updated 10)) 8 = .ok (some (70, 70, 0)) ∧
    balances (f (.reconciledPosition updated 20)) 8 = .ok (some (80, 80, 0)) ∧
    balances (f (.reconciledPosition updated 21)) 8 = .error .reconcilePayments := by
  repeat' first | apply And.intro | rfl

theorem reconciliationRespectsOriginalBalance :
    let transfer := row "перевод" 7 (.receipt ⟨"А", "Б", .money "RUB", 80, .pay "долг"⟩)
    let paid := {loan with payments := [⟨7, 60⟩]}
    let updated := Debt.ofPosition (paid.position 8) "RUB"
    let f := fun overlap => (⟨terms, [funded 80, snapshot 6, transfer,
      row "сверка" 8 (.reconciledPosition updated overlap)]⟩ : File String String)
    balances (f 39) 8 = .error .reconcilePayments ∧
    balances (f 40) 8 = .ok (some (0, 0, 0)) ∧
    balances (f 60) 8 = .ok (some (20, 20, 0)) := by
  repeat' first | apply And.intro | rfl

theorem repaymentBeforeMaturityReleasesOnlySettledDebt :
    let pay := fun amount => row "перевод" 4 (.receipt ⟨"А", "Б", .money "RUB", amount, .pay "долг"⟩)
    let f := fun amount => (⟨terms, [funded 80, snapshot 3, pay amount]⟩ : File String String)
    balances (f 40) 4 = .ok (some (0, 60, 0)) ∧ account (f 40) 4 = .ok (false, 80, 0, 0) ∧
    account (f 100) 4 = .ok (true, 0, 80, 0) := by
  repeat' first | apply And.intro | rfl

theorem duplicateStageAtOneTimeCountsOnce :
    let f := scheduledRelease false
    let t := {f.terms with calendar := (day 3, "этап") :: f.terms.calendar}
    let recorded := row "тот же этап" 3 (.fact "этап")
    let twice := {f with terms := t, journal := f.journal ++ [recorded, recorded]}
    account twice 3 = .ok (false, 80, 20, 0) ∧ account twice 4 = .ok (false, 60, 40, 0) := by
  exact ⟨rfl, rfl⟩
end SecurityFund

end Obligations.Audit.EarnestSecurityPayment
