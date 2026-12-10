import Obligations.Deposit

namespace Obligations.DepositExamples
open Deposit PluralObligation

private def absent : Obstacles :=
  { cannotPerformBecauseOfFactsBelow := true, creditorAndAuthorizedRecipientAbsentAtPlace := true }
private def uncertain : Obstacles :=
  { cannotPerformBecauseOfFactsBelow := true, obviouslyUncertainCreditor := true }

example :
    route .sinceJune2018 .money .notary (.legal absent) = .ordinaryDeposit ∧
    route .sinceJune2018 .security (.court true) (.legal uncertain) = .ordinaryDeposit ∧
    route .sinceJune2018 .money (.court false) (.legal absent) = .noBasisHere ∧
    route .sinceJune2018 .otherMovable .notary (.legal absent) = .noBasisHere ∧
    route .sinceJune2018 .money .notary (.legal {absent with cannotPerformBecauseOfFactsBelow := false}) =
        .noBasisHere ∧
    route .book2016 .money .notary .contractualClause = .ordinaryDeposit ∧
    route .sinceJune2018 .money .notary .contractualClause = .noBasisHere ∧
    route .sinceJune2018 .otherMovable .notary .jointEscrowApplication = .escrow :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def sale : Sale String String := ⟨"продавец", "покупатель", "станок", 120000⟩
private def entry : Entry .money .notary 10 :=
  (lodge .sinceJune2018 .money .notary (.legal absent) 10 120000).get (by decide)

private def position (d : Entry .money .notary 10) (asOf : Nat) :=
  (d.credited asOf, d.priceCondition sale 10 asOf, d.incomePaidTo asOf 150)

private def collect (d : Entry .money .notary 10) := do
  let notified ← d.step 11 .notifyCreditor
  let wanted ← notified.step 12 .creditorAsks
  wanted.step 14 .payCreditor

private def refund (d : Entry .money .notary 10) := do
  let requested ← d.step 12 .debtorAsks
  requested.step 14 .refundDebtor

private def paidOut := (collect entry).toOption.get (by decide)

-- День 10 — последний день полной оплаты по оговорке о сохранении собственности.
-- Извещение ушло в день 11, выдача состоялась в день 14. Ни одно из этих
-- событий не создаёт второго платежа. Доход для примера равен 150 ₽.
example :
    position entry 9 = (0, false, none) ∧
    position entry 10 = (120000, true, none) ∧
    (collect entry).map (fun d => position d 13) = .ok (120000, true, none) ∧
    (collect entry).map (fun d => position d 14) = .ok (120000, true, some (.creditor, 150)) ∧
    paidOut.priceClaim sale (by decide) 14 = none := by
  repeat' first | rfl | apply And.intro

-- При возврате суммы покупателю продавец может снова требовать
-- первоначальную сумму. Прощение долга в отдельном варианте погашает требование.
example :
    ((entry.step 12 .debtorAsks).map (fun d => position d 12)) = .ok (120000, true, none) ∧
    (refund entry).map (fun d => position d 14) = .ok (0, false, some (.debtor, 150)) ∧
    (refund entry).map (fun d => d.credited 13) = .ok 120000 := ⟨rfl, rfl, rfl⟩

private def refunded := (refund entry).toOption.get (by decide)
example :
    refunded.priceClaim sale (by decide) 14 =
      some ⟨"покупатель", "продавец", .perform (.pay 120000)⟩ ∧
    refunded.priceClaim sale (by decide) 14 true = none := ⟨rfl, rfl⟩

private def afterRequests (first second : Event) := do
  let d ← entry.step 11 first
  d.step 12 second

example :
    (afterRequests .creditorAsks .debtorAsks).map (fun d => d.principal) = .error .creditorHasApplied ∧
    ((afterRequests .debtorAsks .creditorAsks).bind (fun d => d.step 13 .refundDebtor)).map
      (fun d => d.principal) = .error .creditorHasApplied ∧
    ((afterRequests .debtorAsks .creditorAsks).bind (fun d => d.step 13 .payCreditor)).map
      (fun d => d.incomePaidTo 13 150) = .ok (some (.creditor, 150)) ∧
    ((refund entry).bind fun d => d.step 16 .payCreditor).map (fun d => d.principal) =
      .error .alreadyPaidOut ∧
    (entry.step 9 .notifyCreditor).map (fun d => d.principal) = .error .beforeLastEvent :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- Двум кредиторам причитаются равные доли фактически полученного. Депозит
-- допустим из-за установленной невозможности прямой оплаты. В момент внесения
-- денег должник освобождён,
-- а внутреннее требование между кредиторами появляется при выдаче одному из них.
private def group : SolidaryCreditors.External 2 120000 := Account.start .solidaryCreditors
private def people : Parties (Option (Fin 2)) 2 :=
  ⟨by decide, some, fun _ _ h => Option.some.inj h, none, by simp⟩
private def groupBalances (asOf : Nat) :=
  let (remaining, receipt) := paidOut.groupPosition group (by decide) asOf 1
  let duties := do
    let r ← receipt
    let shares ← Division.equal? 2 r.credited
    return (SolidaryCreditors.distribute r shares).claim people id 0
  (remaining, duties)

example :
    groupBalances 9 = (120000, none) ∧ groupBalances 10 = (0, none) ∧
    groupBalances 14 = (0, some (some ⟨some 1, some 0, .perform 60000⟩)) :=
  ⟨rfl, rfl, rfl⟩

end Obligations.DepositExamples
