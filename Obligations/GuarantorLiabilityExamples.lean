import Obligations.GuarantorLiability
import Obligations.GuaranteePresentationExamples

namespace Obligations.GuarantorLiabilityExamples
open IndependentGuarantee Variation GuarantorLiability
open GuaranteePresentationExamples (file policy claim assigned)

private def t (day hour : Nat) : Moment := ⟨day,hour⟩
private def p : GuaranteeResponse.Proceedings String String := ⟨"Г","Т",[],none,[]⟩
private def facts : Evidence String String := {guarantee := "Г", demand := "Т", cash := "RUB"}
-- Учебная годовая ставка 36,50 %. На 70 000 рублей это 70 рублей в обычный день.
private def rates : Interest := {calendar := fun _ => ⟨.common,none,some 3650,none⟩}
private def fund := {assigned with caseData := {assigned.caseData with paymentOrder := fun _ => some 10}}
private def bank (who : String) (n : Nat) := Money.paymentDuty "банк" who (Transfer.mk (.money "RUB")) n
private def outcome (f : File String String) (e := facts) (day := 31) (r := rates) (proc := p) :=
  (assess f proc e r (t day 18)).map fun a => (a.performance,a.interest,a.penalty,a.additional)
private def loss (why : Origin) (n : Nat) : Loss String := ⟨why,t 29 9,t 30 12,"фонд",some true,some n⟩
private def withLoss (why : Origin) (n : Nat) := {facts with losses := [("потеря",loss why n)]}
private def paidLater := {fund with caseData := {fund.caseData with receipts := fund.caseData.receipts ++ ([
  ⟨"Г","Т","банк","фонд",.money "RUB",30,20000⟩,⟨"Г","Т","банк","фонд",.money "RUB",32,50000⟩] : List (Receipt String String))}}
private def limited (limit : LiabilityLimit) (f := fund) := {f with original := {f.original with liabilityLimit := limit}}

example :
    outcome fund facts 28 = .ok (bank "фонд" 70000,0,0,none) ∧
    outcome fund facts 29 = .ok (bank "фонд" 70000,70,0,bank "фонд" 70) ∧
    outcome paidLater facts 30 = .ok (bank "фонд" 50000,140,0,bank "фонд" 140) ∧
    outcome paidLater facts 31 = .ok (bank "фонд" 50000,190,0,bank "фонд" 190) ∧
    outcome paidLater facts 32 = .ok (none,240,0,bank "фонд" 240) ∧
    outcome paidLater facts 35 = .ok (none,240,0,bank "фонд" 240) ∧
    outcome fund (withLoss .principalBreach 150000) = .ok (bank "фонд" 70000,210,0,bank "фонд" 210) ∧
    outcome fund (withLoss .sameDelay 120000) = .ok (bank "фонд" 70000,210,0,bank "фонд" 120000) ∧
    outcome fund (withLoss .sameDelay 100) = .ok (bank "фонд" 70000,210,0,bank "фонд" 210) ∧
    outcome fund (withLoss .otherBankBreach 100) = .ok (bank "фонд" 70000,210,0,bank "фонд" 310) := by
  repeat' first | apply And.intro | rfl

private def ordinaryFault := {facts with conduct := .absenceOfIntentProved}
example :
    outcome (limited (.additional 150)) ordinaryFault = .ok (bank "фонд" 70000,210,0,bank "фонд" 150) ∧
    outcome (limited (.includingPrincipal 100000)) ordinaryFault = .ok (bank "фонд" 70000,210,0,none) ∧
    outcome (limited (.includingPrincipal 100000) paidLater) ordinaryFault 35 = .ok (none,240,0,none) ∧
    outcome (limited (.includingPrincipal 100000) paidLater) {facts with conduct := .intentional} 35 =
      .ok (none,240,0,bank "фонд" 240) ∧
    outcome (limited (.additional 150)) {facts with conduct := .absenceNotProvedInCourt} =
      .ok (bank "фонд" 70000,210,0,bank "фонд" 210) ∧
    outcome (limited (.additional 150)) = .error .limit ∧
    outcome (limited (.additional 300)) = .ok (bank "фонд" 70000,210,0,bank "фонд" 210) := by
  repeat' first | apply And.intro | rfl

private def credit : ReceiptOfRedress String String := ⟨"Г","Т","фонд","RUB",t 31 10,100,some true⟩
example :
    let e := withLoss .sameDelay 300
    let assessed := {e with redress := [("возмещение",credit),("возмещение",credit)]}
    outcome fund assessed = .ok (bank "фонд" 70000,210,0,bank "фонд" 200) ∧
    outcome fund {e with redress := [("чужой платёж",{credit with guarantee := "другая"})]} =
      .ok (bank "фонд" 70000,210,0,bank "фонд" 300) ∧
    outcome fund {e with losses := [("потеря",{loss .sameDelay 300 with attributable := none})]} =
      .error .factsOfLoss ∧
    outcome fund {facts with cash := "USD"} = .error .currency ∧
    outcome fund facts 31 {rates with calendar := fun _ => ⟨.common,none,none,none⟩} = .error .rate ∧
    outcome fund facts 31 {rates with calendar := fun _ => ⟨.leap,none,some 3660,none⟩} =
      .ok (bank "фонд" 70000,210,0,bank "фонд" 210) ∧
    outcome fund facts 31 {rates with lastDay := some 29} = .ok (bank "фонд" 70000,70,0,bank "фонд" 70) ∧
    outcome fund facts 31 {rates with responsibility := fun _ => .excused} = .ok (bank "фонд" 70000,0,0,none) := by
  repeat' first | apply And.intro | rfl

private def paused := {p with hold := some {
  start := t 25 11, duration := .days 4
  grounds := [⟨.unreliableAnnex 0 1,some (t 24 9),some true⟩]}}
private def maturity (day : Nat) := {facts with timing := {special := true, firstLate := some day}}

example :
    outcome fund (maturity 32) 31 = .ok (bank "фонд" 70000,0,0,none) ∧
    outcome fund (maturity 32) 33 = .ok (bank "фонд" 70000,140,0,bank "фонд" 140) ∧
    outcome fund facts 29 rates paused = .ok (bank "фонд" 70000,0,0,none) ∧
    outcome fund facts 30 rates paused = .error .paymentTime ∧
    outcome fund (maturity 30) 31 rates paused = .ok (bank "фонд" 70000,140,0,bank "фонд" 140) ∧
    outcome fund facts 31 {rates with displacedByPenalty := true} = .error .penaltyTerms := by
  repeat' first | apply And.intro | rfl

example :
    let decision := Penalty.decideAmount ⟨.contract,250⟩ none {debtor := .business} none
    let award := decision.map fun result => (⟨"Г","Т","RUB","банк","фонд",t 31 15,31,result,.offset⟩ : PenaltyAward String String)
    let special := {rates with displacedByPenalty := true}
    (award.map fun a => outcome fund {(withLoss .sameDelay 400) with penalty := some a} 31 special) =
      .ok (.ok (bank "фонд" 70000,0,250,bank "фонд" 400)) := by rfl

private def biggerDemand := {claim with requested := 160000}
private def many := file policy biggerDemand
private def goods :=
  let shares := Subject.shares "обыкновенные акции"
  let f := file policy {claim with subject := shares, requested := 100}
  {f with original := {f.original with subject := shares, quantity := some (.fixed 80)}
          caseData := {f.caseData with ordinaryNoncashRules := true}}

example :
    outcome many facts 28 = .ok (bank "покупатель" 100000,0,0,none) ∧
    outcome (file policy {claim with requested := 60000}) facts 29 =
      .ok (bank "покупатель" 60000,60,0,bank "покупатель" 60) ∧
    outcome {many with original := {many.original with quantity := some (.subtract (.fixed 100000) (.observed "возвращено"))}
                       caseData := {many.caseData with observed := fun _ _ => some 40000}} facts 29 =
      .ok (bank "покупатель" 60000,60,0,bank "покупатель" 60) ∧
    outcome goods {facts with losses := [("потери",{loss .sameDelay 1300 with injured := "покупатель"})]} =
      .ok (Money.paymentDuty "банк" "покупатель" (Transfer.mk (.shares "обыкновенные акции")) 80,0,0,
        bank "покупатель" 1300) := by repeat' first | apply And.intro | rfl

example :
    let also := {claim with main := {claim.main with demand := "ещё одно", fromParty := "фонд"}}
    let f := limited (.includingPrincipal 100200)
    let both := {f with caseData := {f.caseData with filings := f.caseData.filings.map (fun xs => also :: xs)}}
    let shared := {ordinaryFault with
      reservedForOthers := some 80
      redress := [("ранее",{credit with demand := "ещё одно",amount := 20})]}
    outcome both ordinaryFault = .error .otherClaims ∧
    outcome both shared = .ok (bank "фонд" 70000,210,0,bank "фонд" 100) ∧
    outcome (limited (.additional 100)) {ordinaryFault with redress := [("сумма",credit)]} =
      .ok (bank "фонд" 70000,210,0,none) := by repeat' first | apply And.intro | rfl

private def changedAt (day : Nat) (reach : Reach String) (authorized := true) :=
  let f := file policy
  let power : ReservedPower String := {scope := .changeLiabilityLimit, includesEarlierDemands := true}
  let written : Variation.Message String String := ⟨"Г","банк","покупатель",t day 10,.paper,none,true,true⟩
  let notice : Notice String String := ⟨"оговорка",.liabilityLimit (.additional 100),written,.reserved,reach⟩
  {f with
    original := {f.original with validity := some ⟨.dispatch,.dated 40⟩,reservedPowers := if authorized then [power] else []}
    events := [⟨t day 12,.notice notice⟩]}

example :
    outcome (changedAt 10 .laterDemands) ordinaryFault =
      .ok (bank "покупатель" 100000,300,0,bank "покупатель" 100) ∧
    outcome (changedAt 10 .laterDemands false) ordinaryFault =
      .ok (bank "покупатель" 100000,300,0,bank "покупатель" 300) ∧
    outcome (changedAt 25 .laterDemands) ordinaryFault =
      .ok (bank "покупатель" 100000,300,0,bank "покупатель" 300) ∧
    outcome (changedAt 25 (.including ["Т"])) ordinaryFault =
      .ok (bank "покупатель" 100000,300,0,bank "покупатель" 100) ∧
    outcome (changedAt 30 (.including ["Т"])) ordinaryFault = .error .limit := by
  repeat' first | apply And.intro | rfl

example :
    let tariff := {rates with calendar := fun day => ⟨.common,none,some (if day ≤ 29 then 3650 else 7300),none⟩}
    let fractional := {rates with calendar := fun _ => ⟨.common,none,some 1000,none⟩}
    let definitelyLate := {p with hold := some {
      start := t 25 11, duration := .days 4
      grounds := [⟨.other "просьба поставщика",some (t 24 9),some true⟩]}}
    outcome paidLater facts 31 tariff = .ok (bank "фонд" 50000,310,0,bank "фонд" 310) ∧
    outcome fund facts 29 fractional = .error .rounding ∧
    outcome fund facts 29 {fractional with rounding := .agreedHalfUp} =
      .ok (bank "фонд" 70000,19,0,bank "фонд" 19) ∧
    outcome fund facts 29 rates definitelyLate = .ok (bank "фонд" 70000,70,0,bank "фонд" 70) ∧
    outcome fund facts 29 {rates with responsibility := fun _ => .unknown} = .error .reasonForDelay := by
  repeat' first | apply And.intro | rfl

example :
    let h : GuaranteeResponse.Hold String := {
      start := t 25 11, duration := .days 7
      grounds := [⟨.other "просьба поставщика",some (t 24 9),some true⟩]}
    let stop := {p with hold := some h}
    let cost : GuaranteeResponse.Loss String := ⟨"фонд",t 29 10,t 30 9,some true,some 1000⟩
    let repayment : GuaranteeResponse.Credit String String := ⟨"расход","фонд",t 31 9,200⟩
    let book : GuaranteeResponse.LossBook String String := {
      guarantee := "Г", demand := "Т", losses := [("расход",cost)], receipts := [("платёж",repayment)]}
    let result := do
      let e ← facts.withHoldLoss fund stop book "расход" (some true) (t 31 18)
      let again ← e.withHoldLoss fund stop book "расход" (some true) (t 31 18)
      outcome fund again 31 rates stop
    result = .ok (bank "фонд" 70000,210,0,bank "фонд" 800) := by rfl

end Obligations.GuarantorLiabilityExamples
