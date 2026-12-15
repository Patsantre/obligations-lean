import Audit.BookOrderRivalInvariant
import Audit.BookOrderRivalUnique
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Rival
open ClaimTransfer.Priority

open ChargeTests BookSanctionTests

def filedTwice (_ : Bool) : Input String := OrderAudit.raw
def part (_ : Bool) := "доля 600"
def registry (out : Bool → Report String) (gs : Bool → DealFacts String String) :=
  sameBook filedTwice [false,true] gs (fun _ => proofAt 150) out part

def rivalNamed (n : String) : Report String :=
  let v := report 150
  {v with risk := {v.risk with earlier := {v.risk.earlier with recipient := n}}}

set_option maxRecDepth 8192
example : registry (fun _ => report 150) (fun _ => enteredIV) = true ∧
    registry (fun i => if i then rivalNamed "Другое лицо" else report 150)
      (fun _ => enteredIV) = false ∧
    registry (fun i => if i then report 75 else report 150) (fun _ => enteredIV) = false ∧
    registry (fun _ => report 150)
      (fun i => if i then {enteredIV with toRival := 151} else enteredIV) = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem common_credit (delta : Observed) (n : Nat) :
    crossCheck (eventFile policy delta true true).journal (receipts true) one [()]
      (fun _ => enteredIV) (fun _ => proofAt n) (fun _ => report n) (fun _ => continued)
      (fun _ => "доля 600") = some true ↔ n = 150 := by
  have eq (b : Option Bool) (x : Bool) :
      b.map (fun p => p && x) = some true ↔ b = some true ∧ x = true := by
    cases b <;> simp
  rw [crossCheck,eq,credit_exact]
  exact ⟨And.left,fun h => by subst n; exact ⟨rfl,rfl⟩⟩
end Rival
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
