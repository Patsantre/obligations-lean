import Obligations.Novation
import Obligations.SecurityExamples

namespace Obligations.NovationExamples
open Novation Discharge
open ClaimTransfer.Statutory (Evidence)
private def t (day : Nat) (order := 0) : Surety.Moment := ⟨day,order⟩
private def yes := Evidence.decided true (t 1)
private def no := Evidence.decided false (t 1)
private abbrev Key := Target String String
private def duty (k : Key) (units : Nat) (payments : List Delay.Entry := []) : Duty String String :=
  let ref := Damages.Ref.mk k.contract k.duty "просрочка" k.debtor k.creditor (t 7)
  ⟨{schedule := ⟨ref,t 1,units,[⟨t 7,units⟩],payments,t 40⟩},true⟩
private def rent : Key := ⟨"аренда","плата","арендатор","арендодатель"⟩
private def repair : Key := {rent with duty := "ремонт"}
private def fine : Key := {rent with duty := "начисленная неустойка"}
private def other : Key := {rent with duty := "расходы на охрану"}
private def performed (k : Key) (id : String) (day : Nat) (part := Extent.whole) : Record String String :=
  ⟨k,id,t day 20,part,yes,.performance yes yes⟩
private def rentBook : Book String String :=
  {duties := [duty rent 100000 [⟨t 8,20000⟩], duty fine 6000, duty other 11000],
   records := [performed repair "акт приёмки" 18]}
private def cash := Subject.money "RUB"
private def deposit : Novation.Security String := ⟨"депозит",.deposit 50000,rent,rent.debtor,true,.whole⟩
private def a : Deed String := {
  id := "соглашение о ремонте",signed := t 10,debtor := rent.debtor,creditor := rent.creditor,
  originals := [⟨rent,⟨cash,.lease⟩,.whole⟩],
  replacement := ⟨repair,⟨.work "ремонт помещения",.works⟩,1,false,t 19⟩,
  intent := .replace,debtorAssented := yes,creditorAssented := yes,form := yes,
  essentialTerms := yes,permittedByLawAndNature := yes,accrued := [⟨rent,fine,false,.whole⟩],
  securities := [deposit]}
private def result (agreement := a) (day := 10) := agreement.apply rentBook (t day 24) (t 40)
private def left (agreement : Deed String) (day : Nat) (key : Key) := do
  let r ← result agreement day
  r.book.remaining key r.cut r.asOf

-- Один старый долг, один акт приёмки и тот же депозит из главы 3.
example : left a 9 rent = .ok 80000 ∧ left a 10 rent = .ok 0 ∧
    (result a 10 >>= Result.replacementClaim) =
      .ok (some ⟨rent.debtor,rent.creditor,.perform (.work "ремонт помещения",1)⟩) ∧
    (result a 18 >>= Result.replacementClaim) = .ok none ∧ left a 18 other = .ok 11000 := by
  repeat' first | apply And.intro | rfl

private def accounts (agreement : Deed String) (day loss : Nat) := do
  let r ← result agreement day
  r.repairAccounts deposit.id loss
example : accounts a 10 0 = .ok (SecurityExamples.repair.accounts 10 .pending) ∧
    accounts a 17 30000 = .ok (SecurityExamples.repair.accounts 17 (.ongoingWithLoss 30000)) ∧
    accounts a 18 30000 = .ok (SecurityExamples.repair.accounts 18 (.endedWithLoss 30000)) ∧
    ((accounts {a with securities := [{deposit with retainedByParties := false}]} 10 0).map
      (·.refundable)) = .ok 50000 := by
  repeat' first | apply And.intro | rfl

private def status (agreement : Deed String) := (result agreement).map (·.status)
private def preservedFine := {a with accrued := [⟨rent,fine,true,.whole⟩]}
private def installmentChange := {a with replacement := {a.replacement with
  terms := ⟨cash,.lease⟩,units := 70000,firstLate := t 23}}
example : left a 10 fine = .ok 0 ∧ left preservedFine 10 fine = .ok 6000 ∧
    status installmentChange = .ok .amendment ∧ status {a with intent := .parallel} = .ok .independent ∧
    status {a with form := no} = .ok .ineffective ∧ status {a with creditorAssented := no} = .ok .ineffective ∧
    status {a with essentialTerms := .pending} = .error (.factNeeded a.id) ∧
    status {a with permittedByLawAndNature := no} = .ok .ineffective := by
  repeat' first | apply And.intro | rfl

private def penalty : Novation.Security String := {deposit with id := "оговорка о пене",method := .penalty}
private def clause : Penalty.Clause String :=
  {debtId := rent.duty,form := .signedDocument,agreedForThisBreach := true,tariff := {dailyBps := 10}}
example : ((result {a with securities := [penalty]}).map
    (fun r => (r.penaltyClause penalty.id clause).map (·.debtId))) = .ok (some repair.duty) ∧
    ((result a).map (fun r => (r.penaltyClause penalty.id clause).map (·.debtId))) = .ok none := ⟨rfl,rfl⟩

private def guarantee : Novation.Security String := ⟨"поручительство",.surety,rent,"банк",true,.whole⟩
private def pledge : Novation.Security String := ⟨"залог",.pledge,rent,"залогодатель",true,.whole⟩
private def assent : Consent String := ⟨guarantee.id,rent,repair,"банк",t 8,.decided true (t 8)⟩
private def secured (consents : List (Consent String)) :=
  {a with securities := [guarantee,pledge],consents}
private def instruments (consents : List (Consent String)) :=
  (result (secured consents)).map (fun r => r.carried.map (·.id))
private def surety : Surety.Terms String String := {
  id := guarantee.id,debtor := rent.debtor,
  creditor := rent.creditor,surety := "банк",formation := .writtenAgreement,
  scope := .specified rent.duty,effectiveFrom := 1,totalPaymentLimit := some 50000}
example : instruments [] = .ok [] ∧ instruments [assent] = .ok [guarantee.id] ∧
    instruments [{assent with newDebt := other}] = .ok [] ∧
    instruments [{assent with effective := t 11}] = .ok [] ∧
    instruments [{assent with expresslyAgreed := .pending}] = .error (.factNeeded guarantee.id) ∧
    ((result (secured [assent])).map (fun r => (r.suretyTerms surety).map (fun terms =>
      (terms.selects repair.duty rent.debtor rent.creditor,
       terms.remainingLimit 10 [⟨rent.duty,8,.principal,20000,some guarantee.id⟩])))) =
      .ok (some (true,some 30000)) := by
  repeat' first | apply And.intro | rfl

-- При сомнении между новацией и отступным первоначальный долг прекращается
-- лишь при согласованном предоставлении. Та же книга хранит исходный платёж.
private def delivered : Accord.Transfer String String := {
  fromParty := rent.debtor,toParty := rent.creditor,item := repair.duty,offered := t 17,
  tendered := yes,conforms := yes,received := some (t 18 20,yes)}
private def accordLeft (day : Nat) := do
  let r ← result {a with intent := .doubtWithAccord} day
  let b ← r.accordBook (.agreed (t 20)) yes (some delivered)
  b.remaining rent r.cut r.asOf
example : accordLeft 10 = .ok 80000 ∧ accordLeft 18 = .ok 0 := ⟨rfl,rfl⟩

private def price : Key := ⟨"продажа","цена","покупатель","продавец"⟩
private def loan : Key := {price with duty := "возврат займа"}
private def priceBook : Book String String := {
  duties := [duty price 100000],
  records := [performed loan "возврат части займа" 12 (.part ⟨0,40000⟩)]}
private def priceDeed : Deed String := {a with
  debtor := price.debtor,creditor := price.creditor,
  originals := [⟨price,⟨cash,.sale⟩,.whole⟩],replacement := ⟨loan,⟨cash,.loan⟩,100000,true,t 21⟩,
  accrued := [],securities := []}
private def trade : ReciprocalPerformance.Exchange String Nat :=
  ⟨price.creditor,price.debtor,10,10000,by decide,by decide,id,id⟩
private def deadlines : ReciprocalPerformance.Terms := {deadline := fun _ => .agreed (.fixed ⟨9,9,by decide⟩)}
private def priceResult := priceDeed.apply priceBook (t 13 24) (t 40)
private def finance := do
  let r ← priceResult.mapError CalculationIssue.history
  let interest ← r.loanInterest (fun _ => some 3650) (fun _ => .common)
  let suspended ← r.suspendPriceLoan price trade deadlines [⟨.provider,9,6⟩]
  let unpaid ← (r.book.remaining loan r.cut r.asOf).mapError CalculationIssue.history
  return (unpaid,interest,suspended)
example : finance = .ok (60000,260,40000) := by rfl

-- Два документа переданы в обратном порядке, первый задублирован. Второй
-- заменяет ремонт новой услугой, а ранние платежи по аренде остаются в книге.
private def service : Key := {rent with duty := "уборка"}
private def second : Deed String := {a with
  id := "соглашение об уборке",signed := t 14,
  originals := [⟨repair,a.replacement.terms,.whole⟩],
  replacement := ⟨service,⟨.service "уборка",.services⟩,1,false,t 30⟩,
  accrued := [],securities := []}
private def sequence := do
  let b ← Novation.history rentBook [second,a,a] (t 15) (t 40)
  let rentDue ← b.remaining rent (t 15) (t 40)
  let repairDue ← b.remaining repair (t 15) (t 40)
  let serviceDue ← b.remaining service (t 15) (t 40)
  return (rentDue,repairDue,serviceDue)
example : sequence = .ok (0,0,1) := rfl

-- В одну новую обязанность можно включить несколько долгов или только
-- определённую часть одного. Ранее уплаченные 20 000 повторно не учитываются.
private def bundle := {a with
  originals := a.originals ++ [Old.mk other ⟨cash,.lease⟩ .whole]}
private def partialRent := {a with
  originals := [⟨rent,⟨cash,.lease⟩,.part ⟨0,50000⟩⟩],accrued := [],securities := []}
example : ((result bundle).map (·.ended)) = .ok [(rent,80000),(other,11000)] ∧
    left bundle 10 other = .ok 0 ∧ ((result partialRent).map (·.ended)) = .ok [(rent,30000)] ∧
    left partialRent 10 rent = .ok 50000 ∧
    ((a.apply {rentBook with duties := [duty rent 100000 [⟨t 8,100000⟩],duty fine 6000]}
      (t 10) (t 40)).map (·.status)) = .ok .noOldDebt := by
  repeat' first | apply And.intro | rfl

-- Казус со с. 324. Та же индивидуальная вещь, иной предмет требования.
private def transferTitle : Key := ⟨"станок № 7","передать в собственность","завод","фабрика"⟩
private def transferUse : Key := {transferTitle with duty := "передать во временное пользование"}
private def machine := {a with
  debtor := transferTitle.debtor,creditor := transferTitle.creditor,
  originals := [⟨transferTitle,⟨.ownership "станок № 7",.sale⟩,.whole⟩],
  replacement := ⟨transferUse,⟨.use "станок № 7",.lease⟩,1,false,t 15⟩,
  accrued := [],securities := []}
example : (do
    let r ← machine.apply {duties := [duty transferTitle 1]} (t 11) (t 11)
    let original ← r.book.remaining transferTitle r.cut r.asOf
    let current ← r.replacementClaim
    return (original,current)) =
      .ok (0,some ⟨"завод","фабрика",.perform (.use "станок № 7",1)⟩) := rfl

end Obligations.NovationExamples
