import Audit.BookStaffTests
namespace Obligations.Audit.BookDelegate
open BookStaff ThirdPartyPayment PerformanceActors

def address (e : Circumstance) (law defect : Option Bool) :=
  run (.thirdParty e) (some true) (some true) (some true) law defect

theorem routing (e : Circumstance) (law defect : Option Bool) :
    address e law defect =
    if e = .absent then (match defect with | none => 4 | some true => 30 | some false => 0)
    else (match law with | none => 5 | some true => 30 | some false => 10) := by
  cases e <;> cases law <;> cases defect <;> repeat' first | rfl | cases ‹Bool›

theorem visibility (law defect : Option Bool) :
    address .existsButNotKnowable law defect = address .creditorKnewOrShouldKnow law defect := by
  rw [routing,routing]
  rfl
end Obligations.Audit.BookDelegate
