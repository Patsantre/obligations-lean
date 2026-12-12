import Obligations.TransferredDefenceExamples
import Obligations.Discharge
import Obligations.DelayMoney

namespace Obligations.Audit.SystematicTransitions

open Surety (Moment)
open ClaimTransfer

private def t (day : Nat) (hour := 18) : Moment := ⟨day, hour⟩
private def tenant := "арендатор"
private def owner := "арендодатель"
private def fund := "фонд"
private def rent := "арендная плата"
private def rub : SecurityPayment.Asset String := .money "RUB"

private def secured : SecurityPayment.File String String :=
  let terms : SecurityPayment.Terms String String :=
    { id := "обеспечение", giver := tenant, holder := owner, asset := rub,
      starts := t 1 9, initial := 5000, rules := [{ debt := rent, condition := "зачислить" }] }
  let debt : SecurityPayment.Debt String String := ⟨rent, tenant, owner, rub, 15000, .payment⟩
  let event := fun id n (e : SecurityPayment.Event String String) =>
    SecurityPayment.Entry.mk terms.id id (t n) e
  ⟨terms, [event "взнос" 2 (.receipt ⟨tenant, owner, rub, 5000, .fund⟩),
           event "аренда" 3 (.arises debt), event "условие" 4 (.fact "зачислить")]⟩

private def proposal : Proposal String String :=
  { id := "уступка", move := ⟨rent, tenant, owner, fund, t 6 9⟩, route := .agreement true true }

private def opening :=
  (ClaimTransfer.File.fromSecurity secured (t 4) (t 15) proposal .ordinary).toOption.get (by decide)

private def notice : Notice String String :=
  { deal := proposal.id, right := rent, sender := owner, addressedTo := tenant,
    namedCreditor := fund, identifiesScope := true, form := .signedPaper,
    sent := t 6 10, delivery := .received (t 9 9) }

private def wire := t 8 15
private def chain : Series String String (SecurityPayment.Asset String) :=
  { base := {opening with notices := [notice], payments := [
      ⟨rent, "перевод старому", wire, .pay ⟨tenant, owner, rub, 4000, false⟩⟩,
      ⟨rent, "перечислено фонду", t 10 12,
        .forward "перевод старому" ⟨owner, fund, rub, 4000, false⟩⟩]} }

private def position (d : Nat) :=
  (chain.atTime (t d)).map fun s => (s.account.holder, s.account.holderBalance, s.account.discharged)

private def amountDischargedAtWire :=
  let beforeWire := (chain.atTime (t 7)).toOption.get (by decide)
  let afterWire := (chain.atTime wire).toOption.get (by decide)
  afterWire.account.discharged - beforeWire.account.discharged

private def principal : Security.Installments String String :=
  let atTransfer := (chain.atTime (t 6)).toOption.get (by decide)
  let n := atTransfer.account.holderBalance
  ⟨rent, opening.claim.debtor, atTransfer.account.holder, 4, n, [⟨6,n⟩], by decide,
   [⟨wire.day,amountDischargedAtWire⟩]⟩

private def refDay := 7
private def schedule :=
  let daily := Delay.Schedule.ofInstallments "аренда" "просрочка" principal refDay (t 15)
  {daily with paid := [⟨wire, amountDischargedAtWire⟩]}
private def discharge : Discharge.Book String String := {duties := [⟨{schedule}, true⟩]}
private def outstanding (cut : Moment) :=
  discharge.remaining (Discharge.Target.ofRef schedule.ref) cut (t 15)
private def rates : Damages.DefaultInterest.Rates String :=
  { depositsFrom := 1, keyFrom := 2, ruble := "RUB", year := fun _ => .common,
    deposits := fun _ _ _ => none, keyRate := fun _ => some 3650 }

private def account := Damages.DefaultInterest.ofInstallments
  "аренда" "просрочка" "RUB" "ЦФО" principal refDay (t 15) rates (fun _ => .liable)

private def file : Damages.File String String :=
  {ref := account.ref, market := {place := "Тула", currency := "RUB"},
   completeThrough := t 15,
   heads := [⟨"потери фонда", t 11, .decided true (t 11), .actual (.established 100 (t 11))⟩]}

private def recovery (day : Nat) := do
  let target := Discharge.Target.ofRef schedule.ref
  let history ← (discharge.history target (t day) (t 15)).mapError
    Damages.DefaultInterest.Issue.damages
  let acc ← history.bindAccount account
  let c ← acc.claims file (t day) (t 15)
  let i ← c.interest
  let d ← c.damages
  return (c.ref.creditor, i, d)

private def review (who : String) (last : Nat) :=
  let facts : Defences.FailureToCooperate String String :=
    {groundId := "проверка", right := rent, debtor := tenant, fromSeat := .original,
     creditor := owner, actionDue := 6, action := ⟨none,none⟩, debtorLearned := none,
     actionNecessary := false, couldOtherwisePay := fun _ => true}
  let bill : Defences.InterestClaim :=
    {dueAtClose := 6, fromExclusive := 6, throughDay := last, close := 18,
     calendar := fun _ => (.common,some 3650)}
  (Defences.reviewInterest chain facts who (t 15) bill).map (·.remainingDemand)

/-- Обеспечение уменьшило долг до уступки, защищённая оплата прежнему
кредитору уменьшила его ещё раз. Перечисление полученного цедентом
не уменьшило базу процентов во второй раз. -/
theorem beforeNoticePaymentAndLoss :
    opening.claim.quantity = 10000 ∧
    position 6 = .ok (fund,10000,0) ∧ position 8 = .ok (fund,6000,4000) ∧
    position 10 = .ok (fund,6000,4000) ∧
    outstanding (t 8 14) = .ok 10000 ∧ outstanding wire = .ok 6000 ∧
    outstanding (t 10) = .ok 6000 ∧
    review fund 8 = .ok 20 ∧ review fund 9 = .ok 26 ∧ review fund 11 = .ok 38 ∧
    review owner 11 = .error .interestBase ∧
    recovery 8 = .ok (fund,20,0) ∧ recovery 9 = .ok (fund,26,0) ∧
    recovery 11 = .ok (fund,38,62) := by
  repeat' first | apply And.intro | rfl

end Obligations.Audit.SystematicTransitions

