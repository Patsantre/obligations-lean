import Obligations.AssignedDelayInterest
import Obligations.ClaimScopeExamples

namespace Obligations.TransferredDefenceExamples
open ClaimTransfer ClaimTransfer.Defences
open Surety (Moment)
private abbrev Asset := SecurityPayment.Asset String
private abbrev Chain := Series String String Asset
private def base := ClaimScopeExamples.splitLease
private def original := base.claim.creditor
private def debtor := base.claim.debtor
private def p := base.proposal
private def fund := p.move.toParty
private def bank := "банк"
private def t (d h : Nat) : Moment := ⟨d,h⟩
private def msg (p : Proposal String String) (received : Moment) : Notice String String := {
  deal := p.id,right := p.move.right,sender := p.move.toParty,addressedTo := p.move.debtor,namedCreditor := p.move.toParty
  identifiesScope := true,form := .signedPaper,sent := p.move.effective,delivery := .received received}
private def letter := msg p (t 9 9)
private def lease : Chain := {base := {base with notices := [letter]}}
private def changed (c : Chain) : Chain := {c with base := {c.base with terms := {edition := .sinceJune2018}}}
private def letters (c : Chain) (ls : List (Notice String String)) := {c with base := {c.base with notices := ls}}
private def failure : FailureToCooperate String String := {
  groundId := "нет необходимого действия",right := base.claim.id,debtor,fromSeat := .original,creditor := original
  actionDue := 4,action := ⟨some 9,none⟩,debtorLearned := some (t 5 8)
  actionNecessary := true,couldOtherwisePay := fun _ => true}
private def bill : InterestClaim := {
  dueAtClose := 4,fromExclusive := 6,throughDay := 11,close := 18,calendar := fun _ => (.common,some 3650)}
private def review (c := lease) (f := failure) (claim := bill) (record : Record String String := {}) :=
  (reviewInterest c f fund (t 12 18) claim record).map fun a => (a.defence,a.claimed,a.excluded,a.remainingDemand)
private def ground := failure.ground (t 12 18)
private def deadline (g : Ground String String) (p : Proposal String String) (received last : Moment) : Deadline String :=
  ⟨g.right,g.id,p.id,received,last⟩
private def act (g : Ground String String) (toP : String) (task : Act) (atTime : Moment) : Communication String String :=
  ⟨g.right,g.id,g.debtor,toP,task,atTime⟩
private def due := deadline ground p (t 9 9) (t 11 18)
private def report := act ground fund .report (t 10 12)
private def access := act ground fund .offerInspection (t 11 18)
private def packet : Record String String := {
  deadlines := [due],communications := [report,access],communicationsCompleteThrough := some (t 12 18)}
private def answer (c : Chain) (g : Ground String String) (atTime : Moment)
    (r : Record String String := {}) (who := fund) := assess c g who atTime r

example :
    review = .ok (.preserved,20,8,12) ∧
    review (changed lease) failure bill packet = .ok (.preserved,20,8,12) ∧
    review (changed lease) failure bill {packet with communications := [report]} = .ok (.disclosureLost,20,0,20) ∧
    review lease {failure with couldOtherwisePay := fun _ => false} = .ok (.notEstablished,20,0,20) ∧
    review lease {failure with couldOtherwisePay := fun day => day ≥ 8} = .ok (.preserved,20,4,16) ∧
    review lease {failure with actionNecessary := false} = .ok (.notEstablished,20,0,20) ∧
    (lease.claimsAt (t 12 18) (fun _ amount => amount)) =
      .ok (some ⟨debtor,original,.perform 6000⟩,some ⟨debtor,fund,.perform 4000⟩) := by
  repeat' first | apply And.intro | rfl

private def paid := {lease with base := {lease.base with payments := [
  ⟨base.claim.id,"первая оплата",t 8 15,.pay ⟨debtor,fund,base.claim.item,2000,false⟩⟩,
  ⟨base.claim.id,"вторая оплата",t 10 12,.pay ⟨debtor,fund,base.claim.item,2000,false⟩⟩]}}
example :
    review paid = .ok (.preserved,12,8,4) ∧
    review lease failure {bill with dueAtClose := 8} = .ok (.preserved,12,0,12) ∧
    review lease failure {bill with calendar := fun _ => (.common,none)} = .error .rate ∧
    review lease failure {bill with fromExclusive := 5} = .error .interestBase ∧
    review lease failure {bill with throughDay := 13} = .error .accrualPeriod := by
  repeat' first | apply And.intro | rfl

example :
    let newLaw := changed lease
    let missing := {packet with communications := []}
    answer newLaw ground (t 11 18) missing = .ok .preserved ∧
    answer newLaw ground (t 11 19) missing = .ok .disclosureLost ∧
    answer newLaw ground (t 11 19) {missing with communicationsCompleteThrough := some (t 11 17)} =
      .error .disclosureEvidence ∧
    answer newLaw ground (t 12 18) = .error .reasonableTime ∧
    answer newLaw ground (t 12 18) {packet with deadlines := [due,due]} = .ok .preserved ∧
    answer newLaw ground (t 12 18) {packet with deadlines := [due,{due with last := t 12 18}]} =
      .error .conflictingDeadlines ∧
    answer newLaw ground (t 12 18) {packet with communications := [report,{access with toParty := original}]} =
      .ok .disclosureLost ∧
    answer newLaw ground (t 12 18) {packet with communications := [report,{access with ground := "другой недостаток"}]} =
      .ok .disclosureLost ∧
    answer newLaw ground (t 12 18) {packet with communications := [report,{access with received := t 11 19}]} =
      .ok .disclosureLost ∧
    answer lease ground (t 12 18) missing = .ok .preserved := by repeat' first | apply And.intro | rfl

-- Отдельный договор подряда из п. 23 Пленума. Даты возникновения
-- недостатка и его обнаружения установлены по результатам осмотра работ.
private def works : Chain :=
  let c := {base.claim with id := "оплата работ",debtor := "заказчик",creditor := "подрядчик"}
  let move := {p with move := {p.move with right := c.id,debtor := c.debtor,fromParty := c.creditor}}
  {base := {base with claim := c,proposal := move,notices := [msg move (t 9 9)]}}
private def defect : Ground String String := ⟨"скрытый недостаток",works.base.claim.id,works.base.claim.debtor,
  .original,works.base.claim.creditor,t 7 8,some (t 11 10),true⟩
example :
    let closing := fun atTime => {defect with arisen := atTime}
    let newLaw := changed works
    let extended := deadline defect works.base.proposal (t 9 9) (t 13 18)
    let told := act defect fund .report (t 11 12)
    let visit := act defect fund .offerInspection (t 12 8)
    answer works defect (t 12 18) = .ok .preserved ∧
    answer works (closing (t 9 9)) (t 12 18) = .ok .preserved ∧
    answer works (closing (t 9 10)) (t 12 18) = .ok .laterGround ∧
    answer newLaw defect (t 10 12) = .ok .preserved ∧
    answer newLaw defect (t 14 12) {deadlines := [extended],communications := [visit,told]} = .ok .preserved ∧
    answer newLaw defect (t 14 12) {deadlines := [extended],communicationsCompleteThrough := some (t 13 18)} =
      .ok .disclosureLost ∧
    answer newLaw defect (t 12 18) {deadlines := [{extended with last := t 10 12}]} = .error .chronology ∧
    answer lease defect (t 12 18) = .ok .wrongClaim := by repeat' first | apply And.intro | rfl

private def atGround (when : Moment) : Ground String String := {ground with arisen := when,learned := some when}
private def next : Proposal String String := {
  id := "У2",move := ⟨base.claim.id,debtor,fund,bank,t 8 9⟩,route := .agreement true true}
private def twice := {lease with subsequent := [⟨next,none⟩]}
example :
    let laterLetter := msg next (t 10 12)
    let c := letters twice [msg p (t 11 9),laterLetter]
    let intermediate := {atGround (t 9 12) with former := fund,fromSeat := .acquired p.id}
    let direct := {atGround (t 12 12) with former := bank,fromSeat := .acquired next.id}
    answer c (atGround (t 10 12)) (t 12 18) {} bank = .ok .preserved ∧
    answer c (atGround (t 10 13)) (t 12 18) {} bank = .ok .laterGround ∧
    answer (letters twice [letter,laterLetter]) intermediate (t 12 18) {} bank = .ok .preserved ∧
    answer c direct (t 12 18) {} bank = .ok .own ∧
    answer c ground (t 12 18) = .ok .noTitle ∧
    answer c {direct with former := fund} (t 12 18) {} bank = .ok .wrongClaim ∧
    answer c {intermediate with arisen := t 5 8} (t 12 18) {} bank = .ok .wrongClaim ∧
    answer c ground (t 21 12) {} bank = .error (.transfer .incompleteHistory) := by
  repeat' first | apply And.intro | rfl

example :
    let unclear := {letter with delivery := .unproved}
    let c := letters lease [unclear]
    let early := {letter with sent := t 5 9,delivery := .received (t 5 10),reportsCompletedTransfer := false}
    let forewarned := letters lease [early]
    let knowledge : Record String String := {awareness := [⟨base.claim.id,p.id,debtor,t 8 12⟩]}
    answer c ground (t 12 18) = .ok .preserved ∧
    answer c (atGround (t 8 10)) (t 12 18) = .error .delivery ∧
    answer (letters lease [unclear,letter]) (atGround (t 10 10)) (t 12 18) = .ok .laterGround ∧
    answer (letters lease [{letter with delivery := .deemed (t 9 9)}]) (atGround (t 9 10)) (t 12 18) = .ok .laterGround ∧
    answer forewarned (atGround (t 9 10)) (t 12 18) = .ok .preserved ∧
    answer forewarned (atGround (t 9 10)) (t 12 18) knowledge = .ok .laterGround ∧
    answer (letters lease [{early with clearFutureDate := true}]) (atGround (t 6 10)) (t 12 18) = .ok .laterGround ∧
    answer (letters lease [{letter with identifiesScope := false}]) (atGround (t 10 10)) (t 12 18) = .ok .preserved := by
  repeat' first | apply And.intro | rfl

example :
    let second := msg next (t 12 9)
    let c := changed (letters twice [letter,second])
    let end2 := deadline ground next (t 12 9) (t 15 12)
    let told := act ground bank .report (t 13 12)
    let papers := act ground bank .offerInspection (t 14 12)
    let both : Record String String := {
      deadlines := [due,end2],communications := [report,access,told,papers],communicationsCompleteThrough := some (t 16 12)}
    let skipped := changed (letters twice [msg p (t 13 8),second])
    answer c ground (t 16 12) both bank = .ok .preserved ∧
    answer c ground (t 16 12) {both with communications := [report,told,papers]} bank = .ok .disclosureLost ∧
    answer c ground (t 16 12) {both with communications := [report,access,told]} bank = .ok .disclosureLost ∧
    answer skipped ground (t 16 12) {deadlines := [end2],communications := [told,papers]} bank = .ok .preserved ∧
    answer c ground (t 16 12) {both with deadlines := [{due with last := t 13 18},end2],
                                         communications := [told,papers]} bank = .ok .preserved := by
  repeat' first | apply And.intro | rfl

end Obligations.TransferredDefenceExamples
