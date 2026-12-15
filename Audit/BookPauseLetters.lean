import Audit.BookPauseCases
namespace Obligations.Audit.BookPause
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open Surety (Moment)
variable {K P : Type}

def letter (who : String) (i : Nat) (grounds : Bool) (days : Option Nat) : Message String String :=
  ⟨"г","т","банк",who,⟨13,2⟩,⟨13,i⟩,
    .suspension (if grounds then [reason] else []) (days.map Duration.days)⟩

def notified (xs : List (Message String String)) :=
  (holdNotices bank {proc good with messages := xs} ⟨13,8⟩).map
    (fun tasks => tasks.map Service.completeAt)

theorem split_delivery :
    notified [letter "фонд" 3 true none,letter "наследник" 4 false (some 7)] =
      .ok [none,none] ∧
    notified [letter "фонд" 3 true none,letter "наследник" 4 true (some 7),
      letter "фонд" 5 false (some 6)] = .ok [none,some ⟨13,4⟩] ∧
    notified [letter "фонд" 3 true none,letter "наследник" 4 true (some 7),
      letter "фонд" 5 false (some 7)] = .ok [some ⟨13,5⟩,some ⟨13,4⟩] := by
  exact ⟨rfl,rfl,rfl⟩

def submitted :=
  let raw := {BookFiling.filing with additions := [{BookFiling.extra with accompaniesRequest := some true}]}
  let source := BookFiling.dossier
  {source with caseData := {source.caseData with filings := some [raw]}}

def decision :=
  (handle submitted {guarantee := "г",demand := "т"} ⟨15,1⟩).map
    (fun item => item.map Report.action)

theorem corrected_refusal :
    decision = .ok (some (.refuse [.nonconforming (.missing "акт")])) := by rfl

end Obligations.Audit.BookPause
