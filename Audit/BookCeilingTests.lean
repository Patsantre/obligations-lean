import Audit.BookCeilingLimit
namespace Obligations.Audit.BookCeiling
open Damages
open Surety (Moment)
variable {K P : Type}

def fact (b : Bool) := ClaimTransfer.Statutory.Evidence.decided b BookRestored.date
def clause (limit : Nat) (intent : Option Bool) : CapClause String :=
  { id := "cap",agreed := ⟨10,0⟩, cap := limit, adhesion := fact false,
    consumerCreditor := fact false, intentionalBreach := (intent.map fact).getD .pending,
    otherBar := fact false }

def run (loss law limit : Nat) (intent : Option Bool) :=
  let f : LimitTerms String String := {ref := BookRestored.ref,clause := some (clause limit intent)}
  f.bound (.byLaw law) loss BookRestored.date BookRestored.date

theorem examples : run 100 80 50 none = .error .intentEvidence ∧
    run 100 80 50 (some true) = .ok 80 ∧ run 100 80 50 (some false) = .ok 50 ∧
    run 40 80 50 none = .ok 40 ∧ run 100 40 50 none = .ok 40 := by
  repeat' first | rfl | apply And.intro

end Obligations.Audit.BookCeiling
