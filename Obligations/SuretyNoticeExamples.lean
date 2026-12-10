import Obligations.SuretyRefund

namespace Obligations.SuretyNoticeExamples
open Surety Security

private def file : RecoveryFile Nat String where
  loan := ⟨51,"заёмщик","банк",1,100000,[⟨5,100000⟩],by decide,[]⟩
  terms := {
    id := 71, debtor := "заёмщик", creditor := "банк", surety := "поручитель"
    scope := .specified 51, formation := .writtenAgreement, effectiveFrom := 0}

private def paired (debtorCash suretyCash : Nat) : ConsecutivePayments Nat String :=
  ⟨file,⟨8,debtorCash⟩,⟨9,suretyCash⟩,by exact Nat.le_succ 8,{},.unsecuredFirst⟩
private def ordinary := paired 60000 100000
private def uninformed : PaymentNotice := {suretyKnownToDebtor := true}

example :
    ordinary.post.map (·.toPaymentSplit) = .ok ⟨40000,60000,60000⟩ ∧
    ordinary.post.map (fun r => r.file.balances 7) = .ok (.ok ⟨100000,0⟩) ∧
    ordinary.post.map (fun r => r.file.balances 8) = .ok (.ok ⟨40000,0⟩) ∧
    ordinary.post.map (fun r => r.file.balances 9) = .ok (.ok ⟨0,40000⟩) ∧
    (paired 100000 100000).post.map (·.toPaymentSplit) = .ok ⟨0,100000,100000⟩ ∧
    (paired 60000 20000).post.map (·.toPaymentSplit) = .ok ⟨20000,0,0⟩ := by
  repeat' first | apply And.intro | rfl

-- Верхний предел 50 тыс. Из переведённых 70 тыс. кредитор мог потребовать
-- 50 тыс. до первого платежа и 40 тыс. после. Только 10 тыс. избытка
-- относятся к повторному исполнению по этому поручительству.
example :
    let p := paired 60000 70000
    let capped := {file with terms := {file.terms with totalPaymentLimit := some 50000}}
    ({p with opening := capped} : ConsecutivePayments Nat String).post.map (·.toPaymentSplit) = .ok ⟨40000,30000,10000⟩ ∧
    ({p with opening := capped, imputation := .securedFirstByAgreement} : ConsecutivePayments Nat String).post.map
      (·.toPaymentSplit) = .ok ⟨0,70000,50000⟩ ∧
    (paired 100001 100000).post.map (·.repeated) = .error .debtorPaymentExceedsBalance := ⟨rfl,rfl,rfl⟩

private def direct := ordinary.elect uninformed 9 .refundFromCreditor
private def regress := ordinary.elect uninformed 9 .recourseAgainstDebtor
private def afterRecourse := regress.bind (·.collect .debtorToSurety 10 25000)
private def afterRefund := afterRecourse.bind (·.collect .creditorToDebtor 11 10000)

example :
    direct.map (·.claim .creditorToSurety) = .ok (some ⟨"банк","поручитель",.perform 60000⟩) ∧
    direct.map (·.claim .debtorToSurety) = .ok none ∧
    regress.map (·.claim .debtorToSurety) = .ok (some ⟨"заёмщик","поручитель",.perform 60000⟩) ∧
    regress.map (·.claim .creditorToDebtor) = .ok none ∧
    afterRecourse.map (·.outstanding .debtorToSurety) = .ok 35000 ∧
    afterRefund.map (·.claim .creditorToDebtor) = .ok (some ⟨"банк","заёмщик",.perform 15000⟩) ∧
    (afterRefund.bind (·.collect .creditorToDebtor 12 15001)).map (·.repeated) = .error .exceedsClaim ∧
    (afterRefund.bind (·.collect .creditorToSurety 12 1)).map (·.repeated) = .error .exceedsClaim := by
  repeat' first | apply And.intro | rfl

example :
    uninformed.duty "заёмщик" "поручитель" 51 ordinary.debtorPayment 7 = none ∧
    uninformed.duty "заёмщик" "поручитель" 51 ordinary.debtorPayment 8 =
      some ⟨"заёмщик","поручитель",.perform (.notifyImmediately 51 60000)⟩ ∧
    ({uninformed with delivery := .received 10}).duty "заёмщик" "поручитель" 51 ordinary.debtorPayment 10 =
      none := ⟨rfl,rfl,rfl⟩

private def optionsAt (n : PaymentNotice) := (ordinary.elect n 9 .recourseAgainstDebtor).map (·.repeated)
example :
    optionsAt {uninformed with delivery := .deemedDelivered 8} =
      .error (.assessOrdinaryRestitution .informedBeforePaying) ∧
    optionsAt {uninformed with delivery := .received 9, beforeOnSameDay := true} =
      .error (.assessOrdinaryRestitution .informedBeforePaying) ∧
    optionsAt {uninformed with delivery := .received 9, beforeOnSameDay := false} = .ok 60000 ∧
    optionsAt {uninformed with delivery := .received 10} = .ok 60000 ∧
    optionsAt {uninformed with suretyKnownToDebtor := false} =
      .error (.assessOrdinaryRestitution .suretyUnknownToDebtor) ∧
    optionsAt {uninformed with suretyAlreadyKnew := true} = .error (.assessOrdinaryRestitution .knewIndependently) ∧
    (ordinary.elect uninformed 8 .recourseAgainstDebtor).map (·.repeated) = .error .paymentNotYetMade := by
  repeat' first | apply And.intro | rfl

example :
    let f := (paired 100000 100000).elect uninformed 9 .recourseAgainstDebtor (.intentionalDoubleCollection 3000)
    let paid := f.bind (·.collect .debtorToSurety 10 100000)
    f.map (·.claim .damagesToDebtor) = .ok none ∧
    paid.map (·.claim .creditorToDebtor) = .ok (some ⟨"банк","заёмщик",.perform 100000⟩) ∧
    paid.map (·.claim .damagesToDebtor) = .ok (some ⟨"банк","заёмщик",.perform 3000⟩) ∧
    afterRefund.map (·.claim .damagesToDebtor) = .ok none := by
  repeat' first | apply And.intro | rfl

private def informed : ObjectionNotice where
  demandOn := 6
  lastOpportunity := 9
  ordered := by decide
  joinedToCase := .received 7
  objectionKnownFrom := 6
  evidenceAvailableOn := some 7

private def disclosed := {informed with reportedToSurety := .received 8, evidenceSent := .deemedDelivered 9}
private def omitted := {disclosed with response := .omitted}
example :
    informed.outstanding 6 = ⟨false,false⟩ ∧
    disclosed.outstanding 7 = ⟨true,true⟩ ∧ disclosed.outstanding 8 = ⟨false,true⟩ ∧
    disclosed.outstanding 9 = ⟨false,false⟩ ∧
    informed.status = .cannotRaiseAgainstSurety ∧
    ({informed with joinedToCase := .undelivered}).status = .preserved ∧
    ({informed with reportedToSurety := .received 8}).status = .cannotRaiseAgainstSurety ∧
    ({informed with reportedToSurety := .received 8, evidenceAvailableOn := some 10}).status = .preserved ∧
    omitted.status = .preserved ∧
    ({informed with objectionKnownFrom := 10}).status = .preserved ∧
    ({informed with retainedByAgreement := true}).status = .preserved := by
  repeat' first | apply And.intro | rfl

private def afterDispute := {file with journal := [Receipt.mk 51 10 .principal 100000 (some 71)]}
private def debt := loanDebt file.loan .binding {} 9 []
private def internal (n : ObjectionNotice) :=
  transferredClaim afterDispute debt 9 12 [⟨.expiredLimitation,n⟩]
example :
    internal informed = .ok (some ⟨"заёмщик","поручитель",.perform 100000⟩) ∧
    internal {informed with joinedToCase := .undelivered} = .ok none ∧
    internal omitted = .ok none ∧ internal {informed with retainedByAgreement := true} = .ok none ∧
    internal {informed with bindingRulingOnIssue := true} = .error .earlierDecisionRequired ∧
    internal {informed with objectionKnownFrom := 20} = .ok (some ⟨"заёмщик","поручитель",.perform 100000⟩) := by
  repeat' first | apply And.intro | rfl

-- Два независимых возражения. Должник промолчал о давности. О недопоставке
-- на 40 тыс. сообщил, но поручитель не заявил это возражение в суде.
example :
    let agreement : Sale String (String × Nat) := ⟨"поставщик","покупатель",("прибор",10),100000⟩
    let exchange := ReciprocalPerformance.Exchange.ofSale agreement 10000 (by decide) (by decide) (by decide)
    let delivery : ReciprocalPerformance.Terms := {deadline := fun _ => .agreed (.fixed ⟨5,5,by decide⟩)}
    let priceFile := {file with
      loan := {file.loan with debtor := agreement.buyer, creditor := agreement.seller}
      terms := {file.terms with debtor := agreement.buyer, creditor := agreement.seller}
      journal := afterDispute.journal
      returnedToSurety := [⟨11,10000⟩]}
    let assessment := saleDispute exchange 51 delivery [⟨.provider,5,6⟩] 9 true
    assessment.map (fun (price, h) => transferredClaim priceFile price 9 12
      [⟨.expiredLimitation,informed⟩,⟨.suspendedPrice h.suspendedPrice,omitted⟩]) =
      .ok (.ok (some ⟨"покупатель","поручитель",.perform 50000⟩)) := rfl

end Obligations.SuretyNoticeExamples
