import Obligations.ClaimTransferCosts
import Obligations.SecurityPaymentExamples

namespace Obligations.ClaimTransferExamples
open ClaimTransfer
open Surety (Moment)
private abbrev A := SecurityPayment.Asset String
private abbrev F := File String String A
private abbrev R := Entry String (Posting String String A)
private def t (d h : Nat) : Moment := ⟨d,h⟩
private def tenant := "арендатор"
private def old := "арендодатель"
private def assignee := "фонд"
private def rub : A := .money "RUB"
private def move : Proposal String String := {
  id := "У",move := ⟨"ущерб",tenant,old,assignee,t 6 9⟩,route := .agreement true true}
private def source := SecurityPaymentExamples.competing true
private def opening := t 4 18
private def fileFrom (s : SecurityPayment.File String String) :=
  File.fromSecurity s opening (t 20 20) move .ordinary
private def agreed : Consent String String := ⟨"У",tenant,assignee,t 6 8⟩
private def msg (sender := old) : Notice String String := {
  deal := "У",right := "ущерб",sender,addressedTo := tenant,namedCreditor := assignee,
  identifiesScope := true,form := .signedPaper,sent := t 6 10,delivery := .received (t 8 12)}
private def wire (id : String) (day hour : Nat) (who : String) (amount : Nat) : R :=
  ⟨"ущерб",id,t day hour,.pay ⟨tenant,who,rub,amount,false⟩⟩
private def forward (id original : String) (day hour amount : Nat) : R :=
  ⟨"ущерб",id,t day hour,.forward original ⟨old,assignee,rub,amount,false⟩⟩
private def flows := [wire "старому" 7 12 old 4000,wire "ошибочно" 8 14 old 3000,
  forward "передано" "старому" 9 9 4000,forward "дошло" "ошибочно" 10 9 2000,wire "новому" 11 10 assignee 4000]

/-- Значение извлечено из успешно вычисленной выписки; если прежний
расчёт перестанет давать такой документ, Lean потребует исправить доказательство. -/
def lease : File String String (SecurityPayment.Asset String) :=
  (fileFrom source).toOption.get (by decide)
private def history : F := {lease with notices := [msg],payments := flows}
private def snapshot (f : F) (day : Nat) (hour := 18) := (f.atTime (t day hour)).map fun s =>
  (s.holder,s.remaining,s.toForward,s.misdirected,s.otherUnapplied)

example :
    lease.claim.quantity = 10000 ∧ lease.claim.id = "ущерб" ∧
    ((fileFrom (SecurityPaymentExamples.competing false)).map (fun f => f.claim.quantity)) =
      .error (.security .allocation) ∧
    snapshot history 5 = .ok (old,10000,0,0,0) ∧ snapshot history 6 9 = .ok (assignee,10000,0,0,0) ∧
    snapshot history 7 = .ok (assignee,6000,4000,0,0) ∧ snapshot history 8 = .ok (assignee,6000,4000,3000,0) ∧
    snapshot history 9 = .ok (assignee,6000,0,3000,0) ∧ snapshot history 10 = .ok (assignee,4000,0,1000,0) ∧
    snapshot history 11 = .ok (assignee,0,0,1000,0) := by repeat' first | apply And.intro | rfl

example :
    let duties := (history.atTime (t 7 18)).map fun s =>
      (s.claim history.claim SecurityPayment.Delivery.mk,s.forwardDuty history SecurityPayment.Delivery.mk)
    duties = .ok (some ⟨tenant,assignee,.perform ⟨rub,6000⟩⟩,some ⟨old,assignee,.perform ⟨rub,4000⟩⟩) ∧
    snapshot {history with payments := flows.reverse ++ [wire "старому" 7 12 old 4000]} 11 = snapshot history 11 ∧
    snapshot {history with payments := flows ++ [wire "старому" 7 12 old 1000]} 7 = .error .conflict ∧
    snapshot {history with payments := flows ++ [wire "вторая операция" 7 12 old 1000]} 7 = .error .ambiguousOrder ∧
    snapshot {history with payments := flows ++ [forward "повторный перевод" "старому" 12 12 1]} 12 =
      .error .unsupportedRemittance ∧ snapshot history 21 = .error .incompleteHistory := by
  repeat' first | apply And.intro | rfl

-- В прежней выписке возможен платёж до уступки. Тогда у цедента ко дню
-- сделки может совсем не оказаться требования к арендатору.
example :
    let paid := {history with payments := [wire "платёж" 5 9 old 15000]}
    let partialPay := {history with payments := [wire "платёж" 5 9 old 7000]}
    ((paid.atTime (t 7 9)).map Account.finding) = .ok .noExistingBalance ∧
    (paid.mainHistory (t 7 9)).map (fun h => h.moves.length) = .ok 0 ∧
    snapshot paid 7 = .ok (old,0,0,0,5000) ∧ snapshot partialPay 7 = .ok (assignee,3000,0,0,0) := by
  repeat' first | apply And.intro | rfl

private def noncash : Claim String String A := {lease.claim with item := .goods "пшеница, кг", monetary := false}
private def finding (p : Proposal String String) (c := lease.claim) (r : Terms := {}) := p.atTime c r (t 7 18)
private def restriction : Terms := {contractualRestriction := true}
private def knows := {move with knewOrShouldKnow := true}

example :
    finding knows lease.claim restriction = .ok .passed ∧
    finding knows noncash restriction = .ok (.challengeable .former382) ∧
    finding knows noncash {restriction with edition := .sinceJune2018} = .ok (.challengeable .nonmoney388) ∧
    finding move noncash restriction = .ok .passed ∧
    finding {knows with annulledOnDebtorSuit := true} noncash restriction = .ok (.annulled .former382) ∧
    finding {knows with consent := some agreed} noncash restriction = .ok .passed ∧
    finding {knows with consent := some {agreed with deal := "иная уступка"}} noncash restriction =
      .ok (.challengeable .former382) ∧
    finding {knows with jointIntentToHarm := true} lease.claim restriction = .ok (.challengeable .abuse) := by
  repeat' first | apply And.intro | rfl

example :
    finding {move with route := .agreement true false} = .ok .noEvent ∧
    finding {move with route := .byLaw .courtOrder true} = .ok .passed ∧
    finding {move with route := .byLaw .suretyPayment false} = .ok .noEvent ∧
    finding {knows with route := .executionSale true} noncash restriction = .ok .passed ∧
    finding {knows with route := .insolvencySale true} noncash restriction = .ok .passed ∧
    finding {knows with route := .executionSale false} noncash restriction = .ok .noEvent ∧
    finding move noncash {absentStatutoryConsent := some .needsQualification} = .error .specialLaw ∧
    finding {move with consent := some agreed} noncash {absentStatutoryConsent := some .noTransfer} = .ok .passed ∧
    finding {move with move := {move.move with toParty := tenant}} = .ok .passed ∧
    finding {move with move := {move.move with debtor := "другой должник"}} = .ok .wrongRight := by
  repeat' first | apply And.intro | rfl

private def noticeCase (ns : List (Notice String String)) (dest := old) : F :=
  {history with notices := ns,payments := [wire "исполнение" 8 15 dest 10000]}
example :
    let late := {msg with delivery := .received (t 8 17)}
    let unclear := {msg with delivery := .unproved}
    let unconfirmed := msg assignee
    snapshot (noticeCase [late]) 8 = .ok (assignee,0,10000,0,0) ∧
    snapshot (noticeCase [{msg with form := .oral}]) 8 = .ok (assignee,0,10000,0,0) ∧
    snapshot (noticeCase [{msg with right := "пеня"}]) 8 = .ok (assignee,0,10000,0,0) ∧
    snapshot (noticeCase [{msg with delivery := .deemed (t 8 12)}]) 8 = .ok (assignee,10000,0,10000,0) ∧
    snapshot (noticeCase [unconfirmed]) 8 = .ok (assignee,10000,0,10000,0) ∧
    snapshot (noticeCase [{unconfirmed with mayPayOldAgain := some (t 8 14)}]) 8 = .ok (assignee,0,10000,0,0) ∧
    snapshot (noticeCase [unclear]) 8 = .error .noticeEvidence ∧
    snapshot (noticeCase [unclear] assignee) 8 = .ok (assignee,0,0,0,0) ∧
    snapshot (noticeCase [unclear,msg]) 8 = .ok (assignee,10000,0,10000,0) := by
  repeat' first | apply And.intro | rfl

example :
    let bank := {history with
      claim := noncash,proposal := {knows with annulledOnDebtorSuit := true}
      terms := restriction,payments := [⟨"ущерб","поставка",t 8 15,.pay ⟨tenant,assignee,noncash.item,100,false⟩⟩]}
    let free := {bank with notices := [msg assignee]}
    snapshot bank 8 = .ok (old,9900,0,0,0) ∧ snapshot free 8 = .ok (old,10000,0,0,100) := by
  exact ⟨rfl,rfl⟩

/-- Весь платёж адресован уступленной части. Пересылка держателю ограничена
её номиналом; остаток первоначального кредитора в обоих случаях сохраняется. -/
private def partialFormerAt (ns : List (Notice String String)) (onward : List R) (cut : Moment) :=
  let f := {lease with
    scope := {lease.scope with principal := .amount 6000},notices := ns,
    payments := ⟨lease.claim.id,"часть",t 8 15,.payAllocated ⟨tenant,old,rub,7000,false⟩ 0⟩ :: onward}
  (f.atTime cut).map fun s => (s.remaining,s.retained,s.holderBalance,s.receivedBy assignee)

private def partialFormer (ns : List (Notice String String)) (day : Nat) :=
  partialFormerAt ns [forward "перевод" "часть" 9 10 6000] (t day 18)

theorem partial_former_then_forward :
    partialFormer [] 8 = .ok (4000,4000,0,0) ∧ partialFormer [msg] 8 = .ok (10000,4000,6000,0) ∧
    partialFormer [] 9 = .ok (4000,4000,0,6000) ∧ partialFormer [msg] 9 = .ok (4000,4000,0,6000) ∧
    partialFormer [{msg with delivery := .unproved}] 8 = .error .noticeEvidence := by
  repeat' first | apply And.intro | rfl

private def instalmentForwards :=
  [forward "первый перевод" "часть" 9 10 2000,forward "второй перевод" "часть" 9 11 1000,
   forward "третий перевод" "часть" 9 12 3000]

theorem partial_remittances :
    partialFormerAt [] instalmentForwards (t 9 11) = .ok (4000,4000,0,3000) ∧
    partialFormerAt [msg] instalmentForwards (t 9 11) = .ok (7000,4000,3000,3000) ∧
    partialFormerAt [] instalmentForwards (t 9 12) = .ok (4000,4000,0,6000) ∧
    partialFormerAt [msg] instalmentForwards (t 9 12) = .ok (4000,4000,0,6000) ∧
    partialFormerAt [] (instalmentForwards ++ [forward "сверх партии" "часть" 10 10 1]) (t 10 11) =
      .error .unsupportedRemittance := by
  repeat' first | apply And.intro | rfl

private def cost (id : String) (day hour : Nat) (what : CostEvent String String) := Entry.mk "У" id (t day hour) what
private def charges : Costs String String := {
  currency := "RUB",debtorIsIndividual := true
  entries := [cost "комиссия" 9 10 (.incurred tenant "RUB" 600 100 true true),
    cost "необязательная услуга" 9 12 (.incurred tenant "RUB" 150 0 false true),
    cost "обычная затрата" 9 13 (.incurred tenant "RUB" 50 0 true false),
    cost "погашение" 10 11 (.reimbursed old tenant "RUB" 200),
    cost "остаток" 12 12 (.reimbursed assignee tenant "RUB" 300)]}
private def amounts (c : Costs String String) (f := history) (day := 10) :=
  (c.atTime f (t day 18)).map fun b => (b.basis,b.necessaryIncrease,b.solidary.remaining,b.excess)

example :
    amounts charges = .ok (.article382,500,300,0) ∧ amounts charges history 12 = .ok (.article382,500,0,0) ∧
    ((charges.atTime history (t 10 18)).map fun b => (b.claim lease.claim move old id,b.claim lease.claim move assignee id)) =
      .ok (some ⟨old,tenant,.perform 300⟩,some ⟨assignee,tenant,.perform 300⟩) ∧
    amounts {charges with debtorIsIndividual := false} = .ok (.outsideParagraph,0,0,0) ∧
    amounts {charges with debtorIsIndividual := false,applyPlenum18 := true} = .ok (.plenum18,500,300,0) ∧
    amounts charges {history with proposal := {move with consent := some agreed}} = .ok (.outsideParagraph,0,0,0) ∧
    amounts charges {history with proposal := {move with route := .byLaw .succession true}} = .ok (.outsideParagraph,0,0,0) ∧
    amounts {charges with specialSecuritiesRule := true} = .error .specialLaw := by
  repeat' first | apply And.intro | rfl


-- Само периодическое право на содержание и само право на возмещение вреда
-- здоровью. Расчёт отдельной уже начисленной суммы требует своей квалификации.
example :
    let alimony := {lease.claim with id := "содержание",character := .maintenance}
    let transfer := {move with move := {move.move with right := "содержание"},consent := some agreed}
    let health := {lease.claim with character := .lifeOrHealth}
    let personalFile : F := {lease with claim := health}
    finding transfer alimony = .ok .personal ∧
    finding {transfer with route := .byLaw .succession true} alimony = .ok .personal ∧
    finding {move with route := .insolvencySale true} health = .ok .personal ∧
    finding {move with consent := some agreed} {lease.claim with character := .otherInseparable} = .ok .personal ∧
    ((personalFile.atTime (t 8 12)).map fun s => s.claim health SecurityPayment.Delivery.mk) =
      .ok (some ⟨tenant,old,.perform ⟨rub,10000⟩⟩) := by repeat' first | apply And.intro | rfl

example :
    let early := {msg with sent := t 5 8,delivery := .received (t 5 12)}
    let exact := wire "после доставки" 8 12 old 1
    let falseRecipient := {msg with addressedTo := "управляющий"}
    let treated := {history with payments := [⟨"ущерб","получено по доверенности",t 8 13,
      .pay ⟨tenant,old,rub,2000,true⟩⟩]}
    snapshot (noticeCase [early]) 8 = .ok (assignee,0,10000,0,0) ∧
    snapshot (noticeCase [{early with clearFutureDate := true}]) 8 = .ok (assignee,10000,0,10000,0) ∧
    snapshot (noticeCase [falseRecipient]) 8 = .ok (assignee,0,10000,0,0) ∧
    snapshot {history with payments := [exact]} 8 = .ok (assignee,10000,0,1,0) ∧
    snapshot treated 8 = .ok (assignee,8000,2000,0,0) ∧
    snapshot {lease with proposal := {move with route := .byLaw .suretyPayment true}} 8 =
      .ok (assignee,10000,0,0,0) := by repeat' first | apply And.intro | rfl

private def guarantee : IndependentGuarantee.Terms String String := {
  id := "Г",kind := .bankGuarantee,issued := 1,principal := tenant,beneficiary := old,guarantor := "банк"
  secured := "ущерб",subject := .money "RUB",quantity := .fixed 10000,validity := ⟨.dispatch,.dated 20⟩
  callEvent := "убытки не возмещены"}

private def guaranteeResult (f : F) (clause : IndependentGuarantee.AssignmentClause) :=
  (f.mainHistory (t 6 9)).map fun h =>
    let d : IndependentGuarantee.Cession.Deal String String := {
      id := "Уг",instrument := "Г",fromParty := old,toParty := assignee,conditionalOnPermission := true}
    d.assess guarantee clause old h (t 6 9)

example :
    guaranteeResult history .withoutConsent = .ok (.ok .transferred) ∧
    guaranteeResult history .prohibited = .ok (.ok .noClause) ∧
    guaranteeResult {history with payments := [wire "платёж" 5 12 old 10000]} .withoutConsent = .ok (.ok .isolated) := by
  repeat' first | apply And.intro | rfl

example :
    let letter := {msg with sent := t 6 8,delivery := .unproved}
    let f := {history with notices := [letter],payments := [wire "платёж" 6 9 old 2000]}
    let promise := {msg with reportsCompletedTransfer := false}
    snapshot f 6 = .error .noticeEvidence ∧
    (f.mainHistory (t 8 18)).map (fun h => h.moves.length) = .ok 1 ∧
    amounts charges f = .ok (.article382,500,300,0) ∧
    snapshot (noticeCase [promise]) 8 = .ok (assignee,0,10000,0,0) := by repeat' first | apply And.intro | rfl

end Obligations.ClaimTransferExamples
