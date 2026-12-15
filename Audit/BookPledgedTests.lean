import Audit.BookPledgedRecover
namespace Obligations.Audit.BookPledged
open DebtAssumption
open Surety (Moment)

def cover (cl : Clause) (consent : Bool) :=
  (BookInvoke.file 100 cl).securityAt (pledge 70 consent) ⟨4,0⟩ ⟨4,0⟩

theorem status : cover .ordinary false = .ok ⟨.original,10,70⟩ ∧
    cover .ordinary true = .ok ⟨.both,10,70⟩ ∧
    cover .release false = .ok ⟨.ended,10,0⟩ ∧
    cover .release true = .ok ⟨.incoming,10,70⟩ := by
  repeat' first | rfl | apply And.intro

def own (passed : Bool) :=
  let c := pledge 70 false
  let movements := if passed then [AssetMove.mk c.ref 11 6 7 ⟨2,0⟩ ⟨2,0⟩] else []
  (BookInvoke.file 100 .release).securityAt {c with provider := 6,moves := movements} ⟨4,0⟩ ⟨4,0⟩

theorem property : own true = .ok ⟨.incoming,7,70⟩ ∧ own false = .ok ⟨.ended,6,0⟩ := by
  constructor <;> rfl

end Obligations.Audit.BookPledged
