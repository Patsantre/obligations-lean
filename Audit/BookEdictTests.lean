import Audit.BookImpossibleTests
import Obligations.PublicAct
namespace Obligations.Audit.BookEdict
open PublicAct BookStaff BookImpossible BookOverdue

def status (wrong terms nature : Option Bool) :=
  let yes := evidence (some true)
  let no := evidence (some false)
  let a : Ban Nat := {
    id := "u",issuer := ⟨.state,2,3⟩,target := debt.target,issued := time,starts := day 6,
    binding := yes,prevents := yes,legalAlternative := no,causedByDebtorWrong := evidence wrong,
    lift := some ⟨.repealed,day 7,yes⟩,agreementExcludesRevival := evidence terms,
    natureExcludesRevival := evidence nature}
  (a.assess {duties := [debt]} (day 8) (day 8)).map (·.status)

theorem lifted (a b : Option Bool) :
    status (some true) a b = .ok .prohibitionLifted := by rfl

theorem excluded (a b : Option Bool) :
    status (some false) a b =
    if some true ∈ [a,b] then .ok .excludedByTermsOrNature
    else if none ∈ [a,b] then .error (.factNeeded "u") else .ok .restored := by
  cases a <;> cases b <;> repeat' first | rfl | cases ‹Bool›
end Obligations.Audit.BookEdict
