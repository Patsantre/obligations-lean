import Audit.BookEdictTests
import Obligations.Death
namespace Obligations.Audit.BookMortal
open Death BookStaff BookImpossible

def fate (side : Side) (who : Nat) (a b : Option Bool) :=
  let e : Event Nat := ⟨"d",who,time,evidence (some true)⟩
  e.status ⟨debt.target,side,evidence a,evidence b⟩ time time

theorem flip (a b : Option Bool) : fate .debtor 10 a b = fate .creditor 20 a b := by rfl

theorem dual (a b : Option Bool) :
    fate .debtor 10 a b =
    if some true ∈ [a,b] then .ok .personallyEnded
    else if none ∈ [a,b] then .error (.factNeeded "d") else .ok .passes := by
  cases a <;> cases b <;> repeat' first | rfl | cases ‹Bool›
end Obligations.Audit.BookMortal
