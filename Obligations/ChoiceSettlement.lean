import Obligations.ChoiceOfPerformance
import Obligations.Money

/-! Связь между осуществлённым выбором по ст. 308.1, правом на частичное
исполнение по ст. 311 и остатком денежного долга. На всём пути сохраняются
одни и те же должник, кредитор и согласованные варианты исполнения. -/

namespace Obligations.ChoiceSettlement
open ChoiceOfPerformance PartialPerformance Money

structure AlternativeDuty (Party Act : Type) where
  debtor : Party
  creditor : Party
  terms : Alternative (Content Act)

variable {Party Act : Type} {stage : ChoiceStage (Content Act)}
  {initiative : Initiative}

/-- Только юридически действительный выбор из данного обязательства создаёт
здесь обычную обязанность с определённым предметом. Если выбор совершён
самим исполнением, для открытого долга ещё требуется учесть исполненное.
В денежном казусе ниже выбор сделан заявлением до платежа. -/
def AlternativeDuty.fixedDuty (original : AlternativeDuty Party Act) {what : Content Act}
    (_choice : Fixes original.terms stage initiative (.fixed what)) : Obligation Party Act :=
  ⟨original.debtor, original.creditor, what⟩

/-- Независимо от того, кто управомоченно выбрал денежное предоставление,
в согласованном казусе одно предложение части не уменьшает долг. После
её зачисления остаётся точная разница к тем же должнику и кредитору. -/
theorem fromChoiceToBalance (original : AlternativeDuty Party Act) (pay : Nat → Act) (o : Offer)
    (choice : Fixes original.terms stage initiative (.fixed (.perform (pay o.due))))
    (rule : Rule311) (applies : rule.applies) (part : o.IsPart)
    (allowed : ∃ src, rule.permits src o) :
    let duty := original.fixedDuty choice
    rule.MustAccept o ∧
    remainingClaim duty pay o rfl .proposed = some duty ∧
    remainingClaim duty pay o rfl (.credited (Nat.le_of_lt part.2)) =
      some ⟨duty.debtor, duty.creditor, .perform (pay (o.due - o.offered))⟩ := by
  have offeredPositive := part.1
  have below := part.2
  have duePositive : o.due ≠ 0 := by omega
  have remainderPositive : o.due - o.offered ≠ 0 := by omega
  exact ⟨⟨applies, part, allowed⟩, by simp [remainingClaim, PaymentEvent.balance, paymentDuty,
    duePositive, AlternativeDuty.fixedDuty], by simp [remainingClaim, PaymentEvent.balance, paymentDuty,
    remainderPositive, AlternativeDuty.fixedDuty]⟩

private inductive AgreedAct where
  | work
  | pay (rubles : Nat)

private def agreement : AlternativeDuty String AgreedAct where
  debtor := "подрядчик"
  creditor := "заказчик"
  terms := {
    available := fun what => what = .perform .work ∨ what = .perform (.pay 120)
    multiple := ⟨.perform .work, .perform (.pay 120), (by intro h; cases h), Or.inl rfl, Or.inr rfl⟩ }

private def selection : Fixes agreement.terms .awaitingChoice (.choiceBy .debtor)
    (.fixed (.perform (.pay 120))) := .inTime (Or.inr rfl)

/-- Должник своевременно выбрал деньги заявлением. Стороны разрешили внести
100 из 120 рублей. Затем зачислены два платежа в счёт именно этого долга. -/
example :
    let offer : Offer := ⟨120, 100⟩
    let terms : Rule311 := ⟨True, fun src o => src = .terms ∧ o = offer⟩
    let debt := agreement.fixedDuty selection
    let unpaid : Obligation String AgreedAct := ⟨"подрядчик", "заказчик", .perform (.pay 20)⟩
    terms.MustAccept offer ∧
    remainingClaim debt AgreedAct.pay offer rfl .proposed = some debt ∧
    remainingClaim debt AgreedAct.pay offer rfl (.credited (by decide)) = some unpaid ∧
    remainingClaim unpaid AgreedAct.pay ⟨20, 20⟩ rfl (.credited (by decide)) = none := by
  dsimp only
  have first := fromChoiceToBalance agreement AgreedAct.pay ⟨120, 100⟩ selection
    ⟨True, fun src o => src = .terms ∧ o = ⟨120, 100⟩⟩ trivial
    ⟨by decide, by decide⟩ ⟨.terms, rfl, rfl⟩
  exact ⟨first.1, first.2.1, first.2.2,
    fullCreditClosesClaim ⟨"подрядчик", "заказчик", .perform (.pay 20)⟩ AgreedAct.pay 20 rfl⟩

end Obligations.ChoiceSettlement
