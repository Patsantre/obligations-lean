import Obligations.WorkPenalty
import Obligations.DamageExamples

namespace Obligations.PenaltyRecoveryExamples
open Damages Damages.PenaltyRecovery
open Surety (Moment)
private def t (day : Nat) (hour := 12) : Moment := ⟨day,hour⟩
private def yes (day : Nat) := ClaimTransfer.Statutory.Evidence.decided true (t day)
private def f := DamageExamples.constructionLosses
private def r := f.ref
private def build := ContractTransferExamples.construction
private def choices : Choices String String := ⟨t 30,[]⟩
private def clause (n : Nat) : Penalty.Clause String :=
  {debtId := r.duty,form := .signedDocument,agreedForThisBreach := true,tariff := {fine := n}}
private def sanction (n : Nat) : WorkSanction String :=
  {currency := f.market.currency,base := .fixed 0,clause := some (clause n)}
private def term (kind : Kind) : Terms String String := ⟨r,.agreement "условие о соотношении",kind,yes 1⟩
private def elect (side : Remedy) (day : Nat) : Election String String := ⟨r,r.creditor,side,t day,yes day⟩
private def bookCase := {f with heads := [⟨"потеря",t 22,yes 22,.actual (.established 1000000 (t 22))⟩]}
private def check (caseFile := f) (s := sanction 500) (rule : Option (Terms String String) := none)
    (history := choices) (day := 28) (asOf := 30) (source := build) :=
  work source caseFile s rule history (t day) (t asOf) (fun _ => .liable) (fun _ => .liable)
private def both (p d : Nat) : Except (SourceIssue String) (Balances String) := .ok (.payable (.ok p) (.ok d))
private def money (n : Nat) := Money.paymentDuty r.debtor r.creditor (Prod.mk f.market.currency) n

example :
    check bookCase (sanction 800000) = both 800000 200000 ∧
    check f (sanction 500) = both 500 1400 ∧
    check f (sanction 500) (some (term .exclusive)) = both 500 0 ∧
    check f (sanction 500) (some (term .cumulative)) = both 500 1900 ∧
    check f (sanction 500) (some (term .alternative)) = .ok (.alternatives (.ok 500) (.ok 1900)) ∧
    (check f (sanction 500)).map (duties r f.market.currency Prod.mk) =
      .ok (.payable (.ok (money 500)) (.ok (money 1400))) := by repeat' first | apply And.intro | rfl

private def alternative := some (term .alternative)
private def first := elect .penalty 23
private def other := elect .damages 25
private def history (xs : List (Election String String)) : Choices String String := ⟨t 30,xs⟩
private def paid (id : String) (kind : Credit String) (n : Nat) : Receipt String String :=
  ⟨r,id,f.market.currency,t 26,t 26,kind,n⟩
private def receipts := [paid "штраф" .paidPenalty 200,paid "ущерб" .paidDamages 300]
private def capped := {f with receipts,limit := .byLaw 1000}
example :
    check capped (sanction 500) = both 300 700 ∧
    check capped (sanction 500) (some (term .cumulative)) = both 300 700 ∧
    check f (sanction 500) alternative (history [other,first]) 22 =
      .ok (.alternatives (.ok 500) (.ok 1900)) ∧
    check f (sanction 500) alternative (history [other,first]) 28 = both 500 0 ∧
    check f (sanction 500) alternative (history [elect .damages 22,first]) = both 0 1900 ∧
    check f (sanction 500) alternative (history [{first with byParty := r.debtor},other]) = both 0 1900 ∧
    check f (sanction 500) alternative (history [{first with established := .pending},other]) =
      .error (.damages .electionEvidence) ∧
    check f (sanction 500) alternative (history [first,{other with established := .pending}]) = both 500 0 ∧
    check f (sanction 500) alternative (history [first,elect .damages 23]) = .error (.damages .conflictingElections) ∧
    check capped (sanction 500) alternative (history [first]) = .error (.damages .incompatibleCredit) := by
  repeat' first | apply And.intro | rfl

private def uncertain := {f with heads := [⟨"потеря",t 22,yes 22,.actual (.judicial none)⟩]}
private def findings : Penalty.Findings := {
  debtor := .business,motion := .reasonedFirstInstance,clearlyDisproportionate := true,
  exceptionalCase := true,unjustifiedBenefitProved := true}
private def reduced : WorkSanction String := {sanction 800 with
  lastDay := some 22
  review := some ⟨22,t 26,findings,none,some 500,0,.bookGap⟩}
private def oneUnit (reading : Penalty.MinimumUnitReading) : WorkSanction String :=
  {sanction 1 with lastDay := some 22, review := some {
    throughDay := 22, known := t 26, findings, award333 := some 1, minimumUnit := reading}}

example : check f (oneUnit .bookGap) (some (term .cumulative)) =
    .ok (.payable (.error .minimumPenaltyUnitUnresolved) (.ok 1900)) ∧
    check f (oneUnit .keepMinimum) = both 1 1899 := by
  exact ⟨rfl, rfl⟩

private def oral : WorkSanction String := {sanction 500 with clause := some {clause 500 with form := .oral}}
example :
    check uncertain = .ok (.payable (.ok 500) (.error (.estimateRequired "потеря"))) ∧
    check uncertain (sanction 500) (some (term .exclusive)) = both 500 0 ∧
    check {uncertain with limit := .byLaw 0} = both 500 0 ∧
    check uncertain (sanction 500) alternative =
      .ok (.alternatives (.ok 500) (.error (.estimateRequired "потеря"))) ∧
    check f reduced = both 500 1400 ∧
    check f {reduced with review := none} = both 800 1100 ∧
    check f reduced (some (term .cumulative)) choices 25 25 =
      .ok (.payable (.error .penaltyEvidence) (.ok 1900)) ∧
    check f oral (some (term .exclusive)) = both 0 1900 ∧
    check f {sanction 500 with lastDay := some 20} = both 0 1900 ∧
    check f {oral with law := some ⟨{fine := 300},false⟩} = both 300 1600 ∧
    check f (sanction 500) (some {term .exclusive with applies := .decided false (t 1)}) = both 500 1400 := by
  repeat' first | apply And.intro | rfl

private def accept (day hour n : Nat) :=
  let row := ClaimTransfer.Entry.mk r.duty "поздняя приёмка" (t day hour)
    (DebtAssumption.Posting.external (Key := String) ⟨r.debtor,r.creditor,"секция",n,.principal⟩)
  {build with performance := build.performance ++ [row]}
private def daily : WorkSanction String := {
  currency := f.market.currency,base := .unfinished 1000,
  clause := some {clause 0 with tariff := {dailyBps := 100}},lastDay := some 24}
example :
    check f daily none choices 28 30 (accept 22 9 2) = both 120 1780 ∧
    check f daily none choices 28 30 (accept 22 0 4) = both 80 1820 ∧
    check f daily none choices 28 30 (accept 20 23 4) = both 0 0 ∧
    check {f with receipts := [paid "только штраф" .paidPenalty 500]} (sanction 500) = both 0 1400 := by
  repeat' first | apply And.intro | rfl

end Obligations.PenaltyRecoveryExamples
