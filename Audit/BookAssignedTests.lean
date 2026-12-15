import Audit.BookProhibitTests
import Obligations.AssignedSetoff
namespace Obligations.Audit.BookAssigned
open AssignedSetoff BookProhibit BookOverdue

def amount (r : Reading) (basis due boundary : Nat) (demand : Bool) :=
  let n := notice due (some false) (some false)
  let d : Discharge.Duty String Nat := ⟨{schedule := ⟨⟨"a","a","e",20,10,day basis⟩,
    day basis,1,[],[],day 20⟩},true⟩
  let m := if demand then {n with active := {n.active with term := .onDemand none}} else n
  eligible r m d (day basis) (day 20) (some (day boundary))

def strict (basis due boundary : Nat) (demand : Bool) :=
  if basis < boundary then amount .inclusive322 basis due boundary demand else .ok 0

theorem boundaryCase (b : Nat) (h : b ≤ 20) :
    amount .inclusive322 b b b true = .ok 1 ∧ strict b b b true = .ok 0 := by
  constructor
  · change (if ((day 20).before (day b) || !ClaimTransfer.Defences.survives (day b) (some (day b)) || false ||
      (true && !ClaimTransfer.Defences.survives (day b) (some (day b)))) = true
      then Except.ok 0 else Except.ok 1) = (Except.ok 1 : Except Issue Nat)
    simp [ClaimTransfer.Defences.aroseAtBoundary,day,Surety.Moment.before,h]
  · simp [strict]

theorem maturity : amount .inclusive322 1 10 10 false = .ok 0 ∧
    amount .plenum54 1 10 10 false = .ok 1 := by exact ⟨rfl,rfl⟩
end Obligations.Audit.BookAssigned
