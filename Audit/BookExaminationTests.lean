import Audit.BookExaminationNotice
namespace Obligations.Audit.BookExamination
open IndependentGuarantee IndependentGuarantee.Examination IndependentGuarantee.Presentation
open PerformanceTerm
open Surety (Moment)
variable {K P : Type}

open BookFiling (base extra dossier)
def data (mode : Option Bool) (atDay : Nat) (empty : Bool) :=
  let ann := {extra with accompaniesRequest := mode, sent := ⟨12,2⟩, delivery := .received ⟨atDay,1⟩,annexes := if empty then [] else extra.annexes}
  {dossier with caseData := {dossier.caseData with filings := some [{base with additions := [ann]}]}}

def days (f : Variation.File String String) :=
  (schedule f base.main.demand ⟨18,3⟩).map fun
    | .running m w => some (m.day,w.first,w.last)
    | _ => none

theorem boundaries_test :
    days (data (some true) 14 false) = .ok (some (14,15,19)) ∧
    days (data (some false) 14 false) = .ok (some (13,14,18)) ∧
    days (data none 14 false) = .error .enclosuresUnproved ∧
    days (data none 13 false) = .ok (some (13,14,18)) ∧
    days (data none 14 true) = .ok (some (13,14,18)) := by
  repeat' first | apply And.intro | rfl

def message (t : Moment) (xs : List Examination.Task) : Notice String String :=
  ⟨base.main.guarantee,base.main.demand,"банк","наследник",t,xs⟩

def waiting (events : List (Notice String String)) :=
  (noticeToPrincipal (data (some true) 14 false) base.main.demand events ⟨14,2⟩).map
    (fun r => (r.duties.filter fun x => x.doneAt.isNone).map NoticeDuty.action)

theorem notice_test :
    waiting [] = .ok [.notify,.copyRequest,.copyAnnex 1 0] ∧
    waiting [message ⟨13,1⟩ [.notify,.copyRequest,.copyAnnex 1 0]] = .ok [.copyAnnex 1 0] ∧
    waiting [message ⟨13,1⟩ [.notify,.copyRequest],message ⟨14,1⟩ [.copyAnnex 1 0]] = .ok [] := by
  repeat' first | apply And.intro | rfl

end Obligations.Audit.BookExamination
