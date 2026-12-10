import Obligations.GuaranteeResponse
import Obligations.GuaranteeReviewExamples

namespace Obligations.GuaranteeResponseExamples
open IndependentGuarantee Variation Presentation GuaranteeResponse
open GuaranteePresentationExamples (file policy claim assigned)

private def t (day hour : Nat) : Moment := ⟨day,hour⟩
private def base := file policy
private def proc : Proceedings String String := ⟨"Г","Т",[],none,[]⟩
private def bank (who : String) (n : Nat) : Obligation String (Transfer String) :=
  ⟨"банк",who,.perform ⟨.money "RUB",n⟩⟩
private def calcDoc : Suspicion String := .unreliableAnnex 0 1
private def basis (why : Suspicion String) : Evidence String := ⟨why,some (t 24 9),some true⟩
private def pause : Hold String := ⟨t 25 11,.days 4,[basis calcDoc],none,none⟩
private def usingHold (h := pause) := {proc with hold := some h}
private def response (f : File String String) (p : Proceedings String String) (time : Moment) :=
  (handle f p time).map (fun r => r.map GuaranteeResponse.Report.action)
private def grade (f : File String String) (h : Hold String) :=
  (suspensionAt f (usingHold h) (t 29 9)).map (fun s => s.map Suspension.grounds)

example :
    let full := bank "покупатель" 100000
    response base (usingHold pause) (t 25 10) = .ok (some (.ordinary (.underReview full))) ∧
    response base proc (t 29 0) = .ok (some (.ordinary (.outstandingAfterDeadline full))) ∧
    response base (usingHold pause) (t 29 23) = .ok (some (.suspended full (t 30 0))) ∧
    response base (usingHold pause) (t 30 0) = .ok (some (.payAfterHold full)) ∧
    response base (usingHold {pause with lifted := some (t 26 12)}) (t 26 12) =
      .ok (some (.payAfterHold full)) ∧
    response base (usingHold {pause with duration := .until (t 25 15)}) (t 25 15) =
      .ok (some (.payAfterHold full)) ∧
    response base (usingHold {pause with duration := .days 7}) (t 32 23) =
      .ok (some (.suspended full (t 33 0))) ∧
    response base (usingHold {pause with duration := .days 7}) (t 33 0) =
      .ok (some (.payAfterHold full)) := by repeat' first | apply And.intro | rfl

private def invalid := {pause with grounds := [basis (.other "просьба принципала")]}
example :
    let held := fun why => {pause with grounds := [basis why]}
    grade base (held calcDoc) = .ok (some .justified) ∧
    grade base (held (.eventAbsent "непоставка")) = .ok (some .justified) ∧
    grade base (held (.invalidObligation "возврат аванса")) = .ok (some .justified) ∧
    grade base (held (.acceptedWithoutObjections "возврат аванса")) = .ok (some .justified) ∧
    grade base (held (.invalidObligation "иной договор")) = .ok (some .unjustified) ∧
    grade base (held (.unreliableAnnex 0 3)) = .ok (some .unjustified) ∧
    grade base invalid = .ok (some .unjustified) ∧
    grade base {pause with grounds := [⟨calcDoc,some (t 25 12),some true⟩]} = .ok (some .unjustified) ∧
    grade base {pause with grounds := [⟨calcDoc,some (t 24 9),none⟩]} = .ok (some .undetermined) ∧
    grade base {pause with grounds := [basis (.other "проверка"),basis calcDoc]} = .ok (some .justified) ∧
    response base (usingHold invalid) (t 29 15) =
      .ok (some (.ordinary (.outstandingAfterDeadline (bank "покупатель" 100000)))) := by
  repeat' first | apply And.intro | rfl

-- Отсутствует именно требуемое платёжное поручение. Покупатель подаёт
-- исправленное самостоятельное требование до истечения срока гарантии.
private def short := {claim with main := {claim.main with
  sent := t 12 9,delivery := .received (t 13 9),annexes := claim.main.annexes.drop 1}}
private def corrected := {claim with main := {claim.main with demand := "Т2",sent := t 18 10}}
private def two := {base with caseData := {base.caseData with filings := some [short,corrected]}}
private def missing : RefusalReason String := .nonconforming (.missing "платёжное поручение")
private def msg (who : String) (atTime got : Moment) (body : Contents String) : GuaranteeResponse.Message String String :=
  ⟨"Г","Т","банк",who,atTime,got,body⟩
private def denied := {proc with
  messages := [msg "покупатель" (t 15 10) (t 16 9) (.refusal []),
    msg "покупатель" (t 15 10) (t 19 9) (.refusal [.statutory missing])]}
private def serviceAt (f : File String String) (p : Proceedings String String) (time : Moment) :=
  (notices f p time).map fun ns => ns.map fun n => (n.duty.creditor,n.firstDelivery,n.completeAt,n.timeliness time)

example :
    response two proc (t 14 9) = .ok (some (.refuse [missing])) ∧
    serviceAt two proc (t 19 15) = .ok [("покупатель",none,none,.late)] ∧
    serviceAt two denied (t 17 15) = .ok [("покупатель",some (t 16 9),none,.open)] ∧
    serviceAt two denied (t 19 15) = .ok [("покупатель",some (t 16 9),some (t 19 9),.late)] ∧
    response two {denied with demand := "Т2"} (t 24 9) =
      .ok (some (.ordinary (.underReview (bank "покупатель" 100000)))) ∧
    response (file policy {claim with main := {claim.main with sent := t 21 17}}) proc (t 24 9) =
      .ok (some (.refuse [.expired])) ∧
    response (file {policy with deadline := .receipt}) proc (t 24 9) = .ok (some (.refuse [.expired])) := by
  repeat' first | apply And.intro | rfl

example :
    let conditional := {base with
      original := {base.original with requiredFacts := ["предусмотренный гарантией факт"]}
      caseData := {base.caseData with satisfies := fun _ day _ => if day ≥ 29 then some false else none}}
    grade conditional pause = .ok (some .justified) ∧
    response conditional (usingHold pause) (t 30 0) =
      .ok (some (.refuse [.failedCondition "предусмотренный гарантией факт"])) ∧
    response assigned (usingHold pause) (t 30 0) = .ok (some (.payAfterHold (bank "фонд" 70000))) ∧
    response {assigned with caseData := {assigned.caseData with receipts :=
      assigned.caseData.receipts ++ [⟨"Г","Т","банк","фонд",.money "RUB",28,70000⟩]}}
      (usingHold pause) (t 30 0) = .ok (some (.ordinary .noBalance)) := by
  repeat' first | apply And.intro | rfl

private def informed := {usingHold pause with messages := [
  msg "покупатель" pause.start pause.start (.suspension [calcDoc] (some (.days 4))),
  msg "поставщик" pause.start (t 25 12) (.suspension [calcDoc] (some (.days 7))),
  msg "поставщик" pause.start (t 26 10) (.suspension [] (some (.until (t 30 0)))),
  {msg "поставщик" pause.start pause.start (.suspension [calcDoc] (some (.days 4))) with demand := "Т2"}]}
example :
    serviceAt base informed (t 25 13) =
      .ok [("покупатель",some pause.start,some pause.start,.timely),
            ("поставщик",some (t 25 12),none,.needsFacts)] ∧
    ((holdNotices base informed (t 26 10)).map (fun ns => ns.map fun n =>
      (n.duty.creditor,n.completeAt,n.timeliness (t 26 10) (some (t 25 16))))) =
      .ok [("покупатель",some pause.start,.timely),("поставщик",some (t 26 10),.late)] := ⟨rfl,rfl⟩

private def buyerLoss : Loss String := ⟨"покупатель",t 29 12,t 31 9,some true,some 1200⟩
private def supplierLoss : Loss String := ⟨"поставщик",t 29 13,t 31 10,some true,some 300⟩
private def costs : LossBook String String := {
  guarantee := "Г",demand := "Т"
  losses := [("проценты",buyerLoss),("проценты",buyerLoss),("расходы",supplierLoss)]}
private def redress : Credit String String := ⟨"проценты","покупатель",t 32 10,200⟩
private def amounts (f : File String String) (h : Hold String) (book : LossBook String String) (time : Moment) :=
  (damages f (usingHold h) book time).map fun ds => ds.map fun d => (d.creditor,
    match d.content with | .perform transfer => transfer.quantity | _ => 0)
example :
    amounts base pause costs (t 31 18) = .ok [] ∧
    amounts base invalid costs (t 30 18) = .ok [] ∧
    amounts base invalid costs (t 31 18) = .ok [("поставщик",300),("покупатель",1200)] ∧
    amounts base invalid {costs with receipts := [("П",redress),("П",redress)]} (t 32 18) =
      .ok [("поставщик",300),("покупатель",1000)] ∧
    amounts base invalid {costs with losses := [("проценты",{buyerLoss with causal := none})]} (t 31 18) =
      .error .causalLink ∧
    amounts base invalid {costs with losses := [("проценты",{buyerLoss with amount := none})]} (t 31 18) =
      .error .lossUnproved ∧
    amounts base {pause with grounds := [⟨calcDoc,none,none⟩]} costs (t 31 18) =
      .error .holdUnresolved := by repeat' first | apply And.intro | rfl

-- В одном требовании покупатель последовательно исправляет две формы
-- документов. Банк мог увидеть обе при первом рассмотрении.
private def strict := {policy with required := [
  ⟨"платёжное поручение",some [.original]⟩,⟨"расчёт",some [.certifiedCopy]⟩]}
private def edition (day hour : Nat) (arrival : Moment) (pay calcForm : CopyForm) :=
  {claim with main := {claim.main with sent := t day hour,delivery := .received arrival,annexes := [
    ⟨"платёжное поручение",pay,some true,[]⟩,⟨"расчёт",calcForm,some true,["непоставка"]⟩]}}
private def firstPacket := edition 12 9 (t 13 9) .copy .copy
private def middlePacket := edition 16 10 (t 17 10) .original .copy
private def finalPacket := edition 22 9 (t 23 10) .original .certifiedCopy
private def chain : Corrections String String := {
  guarantee := "Г", demand := "Т"
  earlier := [⟨firstPacket,t 14 10,["форма поручения"],some true⟩,
              ⟨middlePacket,t 19 10,["форма расчёта"],some true⟩]
  apparentAtFirstReview := ["форма поручения","форма расчёта"],delayCausedByBank := some true}
private def correctedFile (history := chain) (latest := finalPacket) (terms := strict) :=
  let f := file terms latest
  {f with caseData := {f.caseData with corrections := [history]}}
private def wrongCalc : RefusalReason String := .nonconforming (.missing "расчёт")

example :
    response (correctedFile chain) proc (t 14 11) = .ok (some (.refuse [missing,wrongCalc])) ∧
    response (correctedFile chain) proc (t 18 11) = .ok (some (.refuse [wrongCalc])) ∧
    (correctedFile chain).claimFiling "Т" (t 23 9) = .ok none ∧
    (correctedFile chain).filingStatus "Т" (t 24 9) = .ok (.complete (t 12 9) (t 23 10)) ∧
    (correctedFile chain finalPacket {strict with deadline := .receipt}).filingStatus "Т" (t 24 9) =
      .ok (.complete (t 13 9) (t 23 10)) ∧
    response (correctedFile chain) proc (t 24 9) =
      .ok (some (.ordinary (.underReview (bank "покупатель" 100000)))) ∧
    response (file strict finalPacket) proc (t 24 9) = .ok (some (.refuse [.expired])) ∧
    response (correctedFile {chain with delayCausedByBank := some false}) proc (t 24 9) =
      .ok (some (.refuse [.expired])) ∧
    response (correctedFile {chain with apparentAtFirstReview := ["форма поручения"]}) proc (t 24 9) =
      .ok (some (.refuse [.expired])) ∧
    (correctedFile {chain with delayCausedByBank := none}).filingStatus "Т" (t 24 9) =
      .error (.source (.presentation .correctionScope)) ∧
    (correctedFile chain {finalPacket with requested := 140000}).filingStatus "Т" (t 24 9) =
      .error (.source (.presentation .correctionScope)) := by
  repeat' first | apply And.intro | rfl

example :
    let f := correctedFile chain
    let paid := {f with caseData := {f.caseData with receipts :=
      [⟨"Г","Т","банк","покупатель",.money "RUB",24,30000⟩]}}
    let mandate : Recourse String String := {demands := [⟨firstPacket.demandAt (t 12 9),9⟩]}
    response paid proc (t 30 9) = .ok (some (.ordinary (.outstandingAfterDeadline (bank "покупатель" 70000)))) ∧
    ((paid.recovery mandate (t 30 9)).map (·.regular)) = .ok 30000 := ⟨rfl,rfl⟩

private def explanation (f : File String String) (atTime : Moment) (why : Explanation String) :=
  (handle f proc atTime).map (fun r => r.map (fun report => checkExplanation report.review [why]))

example :
    let long := {pause with duration := .days 9}
    let beforeReceipt := {pause with start := t 22 11}
    let full := bank "покупатель" 100000
    response base (usingHold long) (t 27 9) = .ok (some (.unresolvedHold full)) ∧
    response base (usingHold long) (t 33 0) = .ok (some (.ordinary (.outstandingAfterDeadline full))) ∧
    response base (usingHold {long with disputedEffect := some true}) (t 33 0) = .ok (some (.payAfterHold full)) ∧
    (suspensionAt base (usingHold beforeReceipt) (t 24 9)) = .error .beforeReceipt ∧
    explanation (correctedFile chain) (t 14 11) (.statutory wrongCalc) = .ok (some .confirmed) ∧
    explanation base (t 25 11) (.suspicion calcDoc) = .ok (some .unsupported) := by
  repeat' first | apply And.intro | rfl

-- Исправление не погашает уже возникшие обязанности из прежнего удержания.
example :
    let h := {invalid with start := t 13 10, duration := .days 1}
    let expense := {buyerLoss with withheldAt := t 14 9, incurred := t 24 8}
    let book := {costs with losses := [("расход",expense)]}
    let f := correctedFile chain
    amounts f h book (t 24 9) = .ok [("покупатель",1200)] ∧
    ((holdNotices f (usingHold h) (t 24 9)).map List.length) = .ok 2 ∧
    response f (usingHold h) (t 24 9) = .ok (some (.ordinary (.underReview (bank "покупатель" 100000)))) := by
  repeat' first | apply And.intro | rfl

end Obligations.GuaranteeResponseExamples
