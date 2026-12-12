import Obligations.GuaranteeVariation
import Obligations.CoSurety
import Obligations.PenaltyJudgment

namespace Obligations.Audit.SystematicSecurity

section
open IndependentGuarantee Cession Variation

private def time (day order : Nat) : Moment := ⟨day, order⟩
def transferAt := time 6 3
private def guarantee : Document String String := {
  id := "Г", issuerKind := .bank, writing := ⟨.paper, true, some "банк"⟩, issueDate := some 1
  principal := some "должник", beneficiary := some "А", guarantor := some "банк"
  secured := some "покупная цена", subject := .money "RUB", quantity := some (.fixed 100)
  validity := some ⟨.dispatch, .dated 20⟩, callEvent := some "просрочка", assignment := .withoutConsent }

private def movement (giver receiver : String) (when : Moment) : Move String String :=
  ⟨"покупная цена", "должник", giver, receiver, when⟩
private def firstMove := movement "А" "Б" transferAt
private def secondMove (atSecond : Moment) := movement "Б" "В" atSecond
private def firstDeal : Deal String String :=
  {id := "АБ", instrument := "Г", fromParty := "А", toParty := "Б"}
def exampleFile (atSecond : Moment) (ordered : Bool) : File String String := {
  original := guarantee, givenToPrincipal := time 2 0, caseData := {sentOn := some 2}
  mainHistory := {
    moves := [firstMove, secondMove atSecond], completeThrough := some (time 20 0)
    immediate := if ordered then [(firstMove, secondMove atSecond)] else [] }
  events := [⟨transferAt, .assignment firstDeal⟩] }

def firstDecision (f : File String String) :=
  (f.stateAt (time 7 0)).map fun s => (s.holderAt (time 7 0), s.decisions.head?.map Prod.snd)

/-- Проверка основной цепочки А → Б → В и контроль с разными отметками. -/
theorem firstPairedTransferInOrderedChain :
    let same := exampleFile transferAt true
    let later := exampleFile (time 6 4) false
    same.securedCreditor transferAt = .ok "В" ∧
    later.securedCreditor transferAt = .ok "Б" ∧
    later.securedCreditor (time 6 4) = .ok "В" ∧
    firstDecision later = .ok ("Б", some (.assignment .transferred)) ∧
    (exampleFile transferAt false).securedCreditor transferAt =
      .error (.assignment .inconsistentMainHistory) := by
  repeat' first | apply And.intro | rfl

end

section
open Surety PluralObligation

private def people : Parties Nat 2 :=
  ⟨by decide, Fin.val, fun _ _ h => Fin.ext h, 2, fun i => Nat.ne_of_lt i.isLt⟩

/-- Погашение внешнего долга и предел реализации внутреннего расчёта. -/
theorem twoContributingSureties :
    let initial := JointAccount.start (JointCoverage.whole (n := 2) (face := 100))
    let contributed := ((initial.post (.debtor 1) 20).post (.surety 0) 60).post (.surety 1) 20
    contributed.creditorClaims people 3 0 = (none, none) ∧
    contributed.creditorClaims people 3 1 = (none, none) ∧
    contributed.contribution (Division.equal 2 50) people 0 1 0 =
      .error "Требуется распределение расходов между платившими сопоручителями" := by
  repeat' first | apply And.intro | rfl
end

section
open Penalty

def facts : Findings := {debtor := .other, courtRaisedAndDiscussed := true, clearlyDisproportionate := true}

/-- Суд обсудил снижение по своей инициативе. Ветвь с положительной
несоразмерностью требует строгого уменьшения при обычном нижнем пределе. -/
theorem judicialChoice :
    facts.review .contract = .mayReduce ∧
    decideAmount ⟨.contract, 100⟩ none facts none = .error .decisionRequired ∧
    decideAmount ⟨.contract, 100⟩ none facts (some 100) = .error .invalidAward ∧
    decideAmount ⟨.contract, 100⟩ none facts (some 60) = .ok ⟨100, 100, 60⟩ := by
  repeat' first | apply And.intro | rfl

/-- Одни доказанные убытки в размере 100 после снижения неустойки со 100 до 60. -/
theorem lossesAfterReduction :
    (decideAmount ⟨.contract, 100⟩ none facts (some 60)).map
        (fun d => DamagesRule.offset.split d.awarded 100) = .ok ⟨60, 40⟩ ∧
    (decideAmount ⟨.contract, 100⟩ none facts (some 60)).map
        (fun d => DamagesRule.cumulative.split d.awarded 100) = .ok ⟨60, 100⟩ := by
  exact ⟨rfl, rfl⟩
end
end Obligations.Audit.SystematicSecurity

