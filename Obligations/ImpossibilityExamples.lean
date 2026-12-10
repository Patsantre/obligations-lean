import Obligations.Impossibility
import Obligations.Forgiveness

namespace Obligations.ImpossibilityExamples
open Discharge Impossibility
open ClaimTransfer.Statutory (Evidence)
private def t (day : Nat) (order := 0) : Surety.Moment := ⟨day,order⟩
private def yes := Evidence.decided true (t 1)
private def no := Evidence.decided false (t 1)
private def delivery : Key String := ⟨"продажа","картина","продавец","покупатель"⟩
private def price : Key String := ⟨delivery.contract,"цена",delivery.creditor,delivery.debtor⟩
private def refund : Key String := {delivery with duty := "вернуть аванс"}
private def duty (k : Key String) (n : Nat) (divisible : Bool) (late := 21)
    (paid : List Delay.Entry := []) : Duty String String :=
  let ref := Damages.Ref.mk k.contract k.duty "просрочка" k.debtor k.creditor (t late)
  ⟨{schedule := ⟨ref,t 1,n,[⟨t late,n⟩],paid,t 40⟩},divisible⟩
private def entry (k : Key String) (id : String) (day : Nat) (p := Extent.whole) : Record String String :=
  ⟨k,id,t day,p,yes,.performance yes yes⟩
private def painting := duty delivery 1 false
private def base : Book String String := {
  duties := [painting,duty price 120000 true 10 [⟨t 8,120000⟩]],
  records := [entry refund "частичный возврат" 19 (.part ⟨0,50000⟩)]}
private def exchange : ReciprocalPerformance.Exchange String Nat :=
  ⟨delivery.debtor,delivery.creditor,1,120000,by decide,by decide,id,id⟩
private def risk : PriceTerms String := ⟨price,no,no,yes⟩
private def destroyed : Loss String := {
  id := "гибель картины",target := delivery,when := t 15,occurred := yes,
  means := ⟨no,no,yes⟩,debtorRisk := .assessed no,otherCreditorRisk := no,creditorCausedByFault := no}
private def state (e : Loss String) (b : Book String String) (day : Nat) := do
  let r ← e.apply b (t day) (t 30)
  return (r.status,← r.book.remaining e.target r.cut r.asOf,← r.inKind)
private def settlement (e : Loss String) (terms := risk) := do
  let r ← e.apply base (t 20) (t 30)
  let p ← r.price exchange terms
  return (p.creditedBeforeLoss,p.barredByCreditorFault,p.returnPrincipal)

example : state destroyed base 14 = .ok (.unaffected,1,1) ∧
    state destroyed base 15 = .ok (.extinguished,0,0) ∧
    settlement destroyed = .ok (120000,0,120000) ∧
    settlement destroyed {risk with buyerBearsPriceRisk := yes} = .ok (120000,0,0) ∧
    state destroyed {base with records := [entry delivery "передача" 14]} 15 = .ok (.unaffected,0,0) := by
  repeat' first | apply And.intro | rfl

private def returned := do
  let r ← destroyed.apply base (t 20) (t 30)
  let b ← r.withPriceReturn exchange risk refund (t 22)
  let credited ← b.performanceCredits refund .whole (t 20) (t 30)
  return (← b.remaining refund (t 15) (t 30),← b.remaining refund (t 20) (t 30),
    credited.foldl (fun n (e : Delay.Entry) => n+e.amount) 0)
example : returned = .ok (120000,70000,50000) := rfl

-- Дорогая объездная дорога, законный перевозчик и временное перекрытие.
private def temporary := {destroyed with means := ⟨no,no,no⟩,removed := some (t 18,.decided true (t 18))}
example : state {destroyed with means := ⟨yes,no,yes⟩} base 15 = .ok (.stillPossible,1,1) ∧
    state {destroyed with means := ⟨no,yes,yes⟩} base 15 = .ok (.stillPossible,1,1) ∧
    state temporary base 16 = .ok (.temporarilyBlocked,1,0) ∧
    state temporary base 18 = .ok (.stillPossible,1,1) ∧
    state {destroyed with means := ⟨no,.pending,yes⟩} base 15 = .error (.factNeeded destroyed.id) ∧
    (atFormation destroyed.means painting (t 1)).map Option.isSome = .ok false ∧
    (atFormation temporary.means painting (t 1)).map Option.isSome = .ok true ∧
    state {destroyed with when := t 1} base 15 = .error .chronology := by
  repeat' first | apply And.intro | rfl

-- Виноват привлечённый покупателем участник отгрузки. Юридическое
-- отнесение его действий к покупателю установлено по условиям данного дела.
private def buyerCaused := {destroyed with creditorCausedByFault := yes}
private def sellerCaused := {destroyed with debtorRisk := .assessed yes}
private def damageFile (againstSeller : Bool) : Damages.File String String :=
  let (debtor,creditor) := if againstSeller then (delivery.debtor,delivery.creditor) else (delivery.creditor,delivery.debtor)
  let ref := Damages.Ref.mk delivery.contract delivery.duty destroyed.id debtor creditor destroyed.when
  {ref,market := ⟨"Москва","рубль",none,none,none,none,[]⟩,completeThrough := t 40,
   heads := [⟨"доказанные расходы",t 16,yes,.actual (.established 18000 (t 16))⟩],
   receipts := [⟨ref,"выплаченная часть","рубль",t 18,t 18,.paidDamages,5000⟩]}
private def damages (e : Loss String) (b : Book String String) (againstSeller : Bool) := do
  let r ← e.apply b (t 20) (t 30)
  let award ← r.lossAward againstSeller (damageFile againstSeller) (fun _ n => n)
  return award.damagesDuty
example : settlement buyerCaused = .ok (120000,120000,0) ∧
    state sellerCaused base 16 = .ok (.riskRemains,1,0) ∧
    damages sellerCaused base true = .ok (some ⟨delivery.debtor,delivery.creditor,.perform 13000⟩) ∧
    damages buyerCaused base false = .ok (some ⟨delivery.creditor,delivery.debtor,.perform 13000⟩) ∧
    damages destroyed base true = .ok none := by
  repeat' first | apply And.intro | rfl

private def late := duty delivery 1 false 11
private def lateBook : Book String String := {base with duties := [late,duty price 120000 true 10]}
private def fault : Responsibility.Case String String := ⟨late.case.schedule.ref,fun _ =>
  {wrongful := yes,inBusiness := no,grade := some (t 11,.ordinaryNegligence)},some (t 20)⟩
private def delayed := {destroyed with debtorRisk := .duringDelay (t 11) fault yes no}
example : state delayed lateBook 15 = .ok (.riskRemains,1,0) ∧
    damages delayed lateBook true = .ok (some ⟨delivery.debtor,delivery.creditor,.perform 13000⟩) ∧
    state {delayed with when := t 10} lateBook 15 = .ok (.extinguished,0,0) := by
  repeat' first | apply And.intro | rfl

example : (do
    let r ← delayed.apply lateBook (t 17) (t 30)
    let h ← r.performanceHistory
    let before ← h.position h.whole (t 14) (t 30)
    let after ← h.position h.whole (t 17) (t 30)
    return (before.debtorDelay.certain,after.debtorDelay.certain)) = .ok (1,0) := rfl

-- Пять индивидуализированных единиц по 12 000. Первая передана.
-- Из первых трёх в момент гибели оставались непереданными только вторая
-- и третья. Из 24 000 аванса половина относится к уже переданной первой.
private def five : ReciprocalPerformance.Exchange String Nat :=
  ⟨delivery.debtor,delivery.creditor,5,12000,by decide,by decide,id,id⟩
private def lot : Book String String := {
  duties := [duty delivery 5 true,duty price 60000 true 10 [⟨t 8,24000⟩]],
  records := [entry delivery "первая вещь" 9 (.part ⟨0,1⟩)]}
private def partialLoss := {destroyed with extent := .part ⟨0,3⟩}
private def partialBalance := do
  let r ← partialLoss.apply lot (t 16) (t 30)
  let p ← r.price five risk
  return (← r.inKind,← p.book.remaining price (t 16) (t 30),p.returnPrincipal)
example : partialBalance = .ok (2,24000,12000) := rfl

-- Общий денежный остаток может стать нулевым по ст. 416, хотя покупатель
-- не платил. Условие о полной оплате в соглашении из § 9 тогда не наступает.
example : (do
    let unpaid := {base with duties := [painting,duty price 120000 true 10]}
    let r ← destroyed.apply unpaid (t 20) (t 30)
    let p ← r.price exchange risk
    return (← p.book.remaining price (t 20) (t 30),← Forgiveness.fullPayment p.book price (t 20) (t 30))) =
    .ok (0,none) := rfl

end Obligations.ImpossibilityExamples
