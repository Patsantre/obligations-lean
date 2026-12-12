import Audit.ConsistencyCriteria
import Audit.SystematicLiability
import Obligations.CourtPenaltyLoss
import Audit.SystematicPerformance
import Obligations.ChoiceRuling
import Obligations.ReciprocalPerformance
import Audit.SystematicSecurity
import Audit.SystematicSuccession

namespace Obligations.Audit

-- Результаты на текущей модели. Исторические значения сохранены в Baseline323d2da.
example : SystematicSecurity.firstDecision (SystematicSecurity.exampleFile SystematicSecurity.transferAt true) =
    .ok ("Б", some (.assignment .transferred)) := rfl

example : SystematicSuccession.health "супруг" = .ok (.identityUnresolved 100) := rfl

open PerformanceTerm ReciprocalPerformance in
example :
    let job : Exchange String Nat := ⟨"исполнитель", "заказчик", 1, 100, by decide, by decide, id, id⟩
    let terms (term : Term) : Terms := {deadline := fun
      | .provider => .agreed term
      | .customer => .afterFullCounterperformance .immediate}
    let risk : Forecast := ⟨.provider, 5, 1, none, 6, by decide, .received 6⟩
    let refused := fun term => exercised job (terms term) [] .customer .refuse (some risk) (.received 7) 100 7
    refused (.daysAfterDate 10 3 (by decide)) = .ok 100 ∧
    refused (.fixed ⟨11, 13, by decide⟩) = .ok 100 ∧
    refused (.afterEvent ⟨some 10, none⟩ (.calendarDays 3 (by decide))) = .ok 0 := by
  exact ⟨rfl, rfl, rfl⟩

section
open ChoiceTiming ChoiceOfPerformance PerformanceTerm
private def options : Alternative Bool :=
  {available := fun _ => True, multiple := ⟨false, true, by decide, trivial, trivial⟩}
private instance : DecidablePred options.available := fun _ => isTrue trivial
private def review (r : Option Ruling) (asOf : Nat) :=
  reviewChoiceAfterEvent options Deadline.byPerformanceTerm ⟨none, r⟩ (.calendarDays 3 (by decide))
    {} 1 asOf [⟨.notice .creditor (.received 14), true⟩, ⟨.notice .debtor (.received 15), false⟩]

example : review (some ⟨20, some 10⟩) 13 = .agreed none ∧
    review (some ⟨20, some 10⟩) 19 = .agreed (some (15, false)) ∧
    review (some ⟨20, some 10⟩) 20 =
      .interpretationRequired (some (15, false)) (some (14, true)) ∧
    review (some ⟨20, none⟩) 20 = .agreed (some (15, false)) := by
  exact ⟨rfl, rfl, rfl, rfl⟩
end
section
open PerformanceInKind SystematicPerformance

private def item : OrderedItem := ⟨"продажа", "картина", "просрочка", ⟨1,0⟩, ⟨40,0⟩⟩
private def charged (day : Nat) (loss := paintingLoss) :=
  paintingAward.accruedWithLoss item loss ⟨day,0⟩ ⟨30,0⟩

example : charged 14 = .ok 8 ∧ charged 15 = .ok 10 ∧ charged 16 = .ok 10 ∧
    charged 20 = .ok 10 ∧
    charged 20 {paintingLoss with occurred := .pending} = .error (.factNeeded "гибель") ∧
    charged 20 {paintingLoss with target := {paintingLoss.target with duty := "другая вещь"}} = .error .scope ∧
    charged 20 {paintingLoss with means := {paintingLoss.means with
      personally := .decided true ⟨15,0⟩}} = .ok 20 := by
  repeat' first | apply And.intro | rfl
end
open SystematicLiability in
example : reviewedRepair 23 = .ok 80 ∧ reviewedRepair 25 = .ok 130 ∧
    reviewedRepair 23 = itemizedClaim 23 ∧ reviewedRepair 25 = itemizedClaim 25 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

open SystematicLiability in
example : repairWithOrder 100 80 0 = .ok 80 ∧ repairWithOrder 100 60 75 = .ok 135 ∧
    repairWithOrder 150 80 50 = .error (.damages (.conflictingEntry "решение")) ∧
    repairWithOrder 100 80 50 0 = .error (.damages (.conflictingEntry "решение")) ∧
    repairWithOrder 0 0 50 0 = .ok 50 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

open Penalty SystematicSecurity in
example :
    decideAmount ⟨.contract, 1⟩ none facts none = .error .minimumUnitUnresolved ∧
    decideAmount ⟨.contract, 1⟩ none facts none 0 .keepMinimum = .error .decisionRequired ∧
    decideAmount ⟨.contract, 1⟩ none facts (some 0) 0 .keepMinimum = .error .invalidAward ∧
    decideAmount ⟨.contract, 1⟩ none facts (some 2) = .error .invalidAward ∧
    decideAmount ⟨.contract, 2⟩ none facts (some 2) 0 .keepMinimum = .error .invalidAward ∧
    decideAmount ⟨.contract, 5⟩ (some ⟨true,1⟩) facts (some 1) 0 .keepMinimum = .ok ⟨5,1,1⟩ ∧
    decideAmount ⟨.contract, 1⟩ none facts (some 1) 1 = .ok ⟨1,1,1⟩ := by
  repeat' first | apply And.intro | rfl
end Obligations.Audit
