import Obligations.GuaranteeReview
import Obligations.GuaranteePresentationExamples

namespace Obligations.GuaranteeReviewExamples
open IndependentGuarantee Presentation Variation Examination
open GuaranteePresentationExamples (file policy claim separate assigned)

private def t (day hour : Nat) : Moment := ⟨day,hour⟩
private def duty (who : String) (amount : Nat) : Obligation String (Transfer String) :=
  ⟨"банк",who,.perform ⟨.money "RUB",amount⟩⟩
private def ruling (atTime : Moment) (decision : Examination.Decision) : Entry String String :=
  ⟨"Г","Т","банк",atTime,decision⟩
private def pay (f : Variation.File String String) (entries : List (Entry String String)) (atTime : Moment) :=
  (examine f "Т" entries atTime).map (fun answer => answer.map Report.payment)
private def timing (f : Variation.File String String) (entries : List (Entry String String)) (atTime : Moment) :=
  (examine f "Т" entries atTime).map (fun answer => answer.map Report.reviewTiming)
private def dates (f : Variation.File String String) (atTime : Moment) :=
  (schedule f "Т" atTime).map fun s => match s with
    | .running received period => some (received,period.first,period.last)
    | _ => none
private def changeDays (f : Variation.File String String) (days : Nat) :=
  {f with original := {f.original with reviewDays := some days}}

example :
    let base := file policy
    let closed := {base with caseData := {base.caseData with calendar := ⟨[25,28,29]⟩}}
    dates base (t 23 9) = .ok none ∧
    dates base (t 23 10) = .ok (some (t 23 10,24,28)) ∧
    dates closed (t 23 10) = .ok (some (t 23 10,24,30)) ∧
    dates (changeDays base 3) (t 23 10) = .ok (some (t 23 10,24,26)) ∧
    dates (changeDays base 30) (t 23 10) = .ok (some (t 23 10,24,53)) ∧
    dates (changeDays base 31) (t 23 10) = .error (.reviewClause 31) := by
  repeat' first | apply And.intro | rfl

private def split (belongs : Option Bool) : Filing String String :=
  let two := separate 20
  {two with additions := two.additions.map fun p => {p with accompaniesRequest := belongs}}
private def splitFile (belongs : Option Bool) := file {policy with supplements := .linked} (split belongs)
private def note (day hour : Nat) (actions : List Examination.Task) : Examination.Notice String String :=
  ⟨"Г","Т","банк","поставщик",t day hour,actions⟩
private def notices := [
  note 19 10 [.notify,.copyRequest,.copyAnnex 0 0],
  {note 19 9 [.notify] with principal := "иной поставщик"},
  {note 23 14 [.copyAnnex 1 0] with demand := "чужое требование"},
  note 23 8 [.copyAnnex 1 0], note 24 11 [.copyAnnex 1 0]]
private def progress (f : Variation.File String String) (now : Moment) :=
  (noticeToPrincipal f "Т" notices now).map fun s => s.duties.map (fun d => (d.action,d.doneAt))

example :
    let f := splitFile (some true)
    progress f (t 18 20) = .ok [] ∧
    progress f (t 19 10) = .ok [(.notify,some (t 19 10)),(.copyRequest,some (t 19 10)),
      (.copyAnnex 0 0,some (t 19 10))] ∧
    schedule f "Т" (t 23 13) = .ok .awaiting ∧
    dates f (t 23 14) = .ok (some (t 23 14,24,28)) ∧
    progress f (t 23 14) = .ok [(.notify,some (t 19 10)),(.copyRequest,some (t 19 10)),
      (.copyAnnex 0 0,some (t 19 10)),(.copyAnnex 1 0,none)] ∧
    ((noticeToPrincipal f "Т" notices (t 24 12)).map fun s => s.duties.reverse.head?.map
      (fun d => (d.doneAt,d.promptness (t 24 12) none,d.promptness (t 24 12) (some (t 23 18))))) =
      .ok (some (some (t 24 11),.needsFacts,.late)) ∧
    dates (splitFile none) (t 23 14) = .error .enclosuresUnproved ∧
    dates (splitFile (some false)) (t 23 14) = .ok (some (t 19 9,20,24)) ∧
    pay (splitFile (some false)) [] (t 23 14) = .ok (some .noBalance) := by
  repeat' first | apply And.intro | rfl

-- Обязанность рассмотреть письмо с недостатками и уведомить принципала сохраняется.
example :
    let broken := {claim with main := {claim.main with annexes := []}}
    let f := file policy broken
    progress f (t 23 10) = .ok [(.notify,none),(.copyRequest,none)] ∧
    dates f (t 23 10) = .ok (some (t 23 10,24,28)) ∧
    ((examine f "Т" [] (t 23 10)).map fun r => r.map Report.documentary) = .ok (some (.defective .ground)) ∧
    pay f [ruling (t 24 9) .recognized] (t 25 9) = .ok (some .noBalance) ∧
    timing f [] (t 29 9) = .ok (some .noDecisionAfterPeriod) := by
  repeat' first | apply And.intro | rfl

example :
    let f := file policy
    let yes := ruling (t 24 11) .recognized
    let no := ruling (t 24 10) .declined
    pay f [] (t 23 10) = .ok (some (.underReview (duty "покупатель" 100000))) ∧
    pay f [yes] (t 24 11) = .ok (some (.payOnRecognition (duty "покупатель" 100000))) ∧
    timing f [no] (t 24 10) = .ok (some .decidedInTime) ∧
    pay f [no] (t 29 0) = .ok (some (.outstandingAfterDeadline (duty "покупатель" 100000))) ∧
    pay f [yes] (t 24 10) = .ok (some (.underReview (duty "покупатель" 100000))) ∧
    timing f [] (t 28 23) = .ok (some .withinPeriod) ∧
    timing f [ruling (t 29 0) .recognized] (t 29 0) = .ok (some .decidedLate) ∧
    timing f [ruling (t 23 9) .recognized] (t 24 0) = .error .decisionBeforeReceipt ∧
    timing f [yes,{yes with decision := .declined}] (t 24 11) = .error .conflictingDecisions := by
  repeat' first | apply And.intro | rfl

-- Из § 18 берутся та же уступка фонду и подтверждённая выплата 30 000 ₽.
example :
    let yes := ruling (t 23 11) .recognized
    let paid := {assigned with caseData := {assigned.caseData with receipts :=
      assigned.caseData.receipts ++ [⟨"Г","Т","банк","фонд",.money "RUB",27,70000⟩]}}
    pay assigned [yes] (t 23 11) = .ok (some (.payOnRecognition (duty "фонд" 100000))) ∧
    pay assigned [yes] (t 25 12) = .ok (some (.payOnRecognition (duty "фонд" 70000))) ∧
    pay assigned [yes] (t 29 0) = .ok (some (.outstandingAfterDeadline (duty "фонд" 70000))) ∧
    pay paid [yes] (t 29 0) = .ok (some .noBalance) := by
  repeat' first | apply And.intro | rfl

-- Формальная пригодность документа и спор по основному договору.
example :
    let base := file policy
    let objection := {base with caseData := {base.caseData with satisfies := fun _ _ _ => some false}}
    let bad := {claim with main := {claim.main with annexes := claim.main.annexes.map fun a =>
      if a.kind = "расчёт" then {a with conforms := some false} else a}}
    let doubtful := {claim with main := {claim.main with inventoryKnown := false,annexes := []}}
    let court := {base with caseData := {base.caseData with abuseFindings :=
      [⟨"Г","Т","покупатель","банк",26⟩]}}
    pay objection [] (t 25 12) = .ok (some (.underReview (duty "покупатель" 100000))) ∧
    pay court [] (t 25 12) = .ok (some (.underReview (duty "покупатель" 100000))) ∧
    pay court [] (t 26 12) = .ok (some .noBalance) ∧
    ((examine (file policy bad) "Т" [] (t 24 12)).map fun r => r.map Report.documentary) =
      .ok (some (.defective (.missing "расчёт"))) ∧
    dates (file policy doubtful) (t 24 12) = .ok (some (t 23 10,24,28)) ∧
    pay (file policy doubtful) [] (t 24 12) = .error (.caseData (.source (.presentation .inventory))) := by
  repeat' first | apply And.intro | rfl

example :
    let extra := {claim.main with
      sent := t 22 10,delivery := .received (t 23 9)
      annexes := [⟨"пояснения",.original,some true,[]⟩]}
    let f := file policy {claim with additions := [extra]}
    let uncertain := file policy {claim with main := {claim.main with delivery := .unproved}}
    let delayed := file policy {claim with main := {claim.main with sent := t 21 17}}
    let missed := file policy {claim with main := {claim.main with toParty := "другой банк"}}
    dates f (t 23 10) = .ok (some (t 23 10,24,28)) ∧
    pay f [] (t 24 12) = .ok (some (.underReview (duty "покупатель" 100000))) ∧
    ((noticeToPrincipal f "Т" [] (t 24 12)).map fun s => s.duties.map NoticeDuty.action) =
      .ok [.notify,.copyRequest,.copyAnnex 0 0,.copyAnnex 0 1,.copyAnnex 1 0] ∧
    schedule uncertain "Т" (t 24 12) = .ok .receiptUnproved ∧
    pay uncertain [] (t 24 12) = .error (.packet .delivery) ∧
    schedule missed "Т" (t 24 12) = .ok .otherAddressee ∧
    dates delayed (t 24 12) = .ok (some (t 23 10,24,28)) ∧
    pay delayed [] (t 24 12) = .ok (some .noBalance) := by
  repeat' first | apply And.intro | rfl

example :
    ((noticeToPrincipal (splitFile (some true)) "Т" notices (t 23 14)).map NoticeReport.outstanding) =
      .ok [⟨"банк","поставщик",.perform ⟨"Г","Т",.copyAnnex 1 0⟩⟩] := rfl

end Obligations.GuaranteeReviewExamples
