import Audit.NoticeScenarios
import Audit.ThirdPartyTitleTests

namespace Obligations.Audit.NoticeScenarioTests
open ClaimTransfer ClaimTransfer.Defences NoticeScenarios ThirdPartyBookTests
open ThirdPartyTitle ThirdPartyTitleTests

def nextDeal : Proposal Nat String :=
  {id := 34,move := ⟨1,"покупатель","плательщик","фонд",⟨12,0⟩⟩,
   route := .agreement true true}

def secondLetter : Notice Nat String :=
  {letter .unproved with deal := 34,sender := "плательщик",namedCreditor := "фонд",sent := ⟨12,1⟩}

def chain : Series Nat String Unit :=
  {base := {ledger (file 11) with completeThrough := ⟨15,0⟩,notices := [letter .unproved,secondLetter]},
   subsequent := [{proposal := nextDeal}]}

def outcomes (dates : List Surety.Moment) (ground : Surety.Moment) :=
  (scan chain ⟨15,0⟩ {} dates).map fun row =>
    row.2.toOption.map fun o => (o.advice.notifiedPayee,(o.dates.admits ground).toOption)

theorem four_histories :
    outcomes [⟨13,0⟩] ⟨14,0⟩ =
      [some ("продавец",some true),some ("фонд",some false),
       some ("плательщик",some false),some ("фонд",some false)] := by rfl

theorem boundary :
    outcomes [⟨11,2⟩,⟨13,0⟩] ⟨13,0⟩ =
      [some ("продавец",some true),some ("фонд",some true),
       some ("плательщик",some false),some ("фонд",some false),
       some ("плательщик",some true),some ("фонд",some true)] := by rfl

theorem separate :
    (chain.possibleAdviceAt ⟨15,0⟩).toOption.map (List.map Advice.notifiedPayee) =
      some ["продавец","фонд","плательщик","фонд"] ∧
    (originalNoticeDates chain ⟨15,0⟩ {}).bind (fun d => d.admits ⟨14,0⟩) = .error .delivery := by
  exact ⟨rfl,rfl⟩

theorem incompatible_pair :
    (some ("продавец",some false)) ∉ outcomes [⟨13,0⟩] ⟨14,0⟩ := by
  rw [four_histories]
  simp
  decide

end Obligations.Audit.NoticeScenarioTests
