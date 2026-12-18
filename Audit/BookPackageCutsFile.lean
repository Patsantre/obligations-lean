import Audit.BookIncomingCutsComplete
import Audit.BookPackageTests
namespace Obligations.Audit.BookPackageCuts
open BookPaperCuts BookIncomingCuts
open BookAssetCuts (last)
open BookPriceCuts (debt)
open BookAssentCuts (Item)
open Surety (Moment)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option quotPrecheck false

open ContractTransfer
def packageCase (e p prior : Bool) (bad : List Nat) (separate : Option Bool) : Case Nat Nat Item :=
  let incoming := file e p prior
  let credit : Credit Nat Nat Item :=
    {origin := {claim := counter 1 3,contract := 101,category := 7,arose := tick 4,
                available := tick 4,exercise := BookDateCuts.origin.exercise}}
  {source := ⟨101,1,5,last,[credit],[⟨incoming.debt,none⟩],[]⟩,
   agreement, facts := incoming.facts, history := {register := ⟨last,[],[]⟩},
   invalid := bad.map (fun id => ⟨ref,id,⟨50,4⟩⟩),
   severability := separate.map (fun b => ⟨ref,bad,.decided b last⟩)}

def positions (e p prior : Bool) (bad : List Nat) (sep : Option Bool) := do
  let s ← (packageCase e p prior bad sep).statement last last
  let [c] := s.credits | throw Issue.inventory
  let [d] := s.duties | throw Issue.inventory
  return (c.holder,c.remaining,d.mode,d.remaining)

def defects (bad : Bool) : List Nat := if bad then [102] else []
variable (e p prior bad : Bool)
theorem inventory :
    positions e p prior (defects bad) (some true) =
      .ok (some (if bad then 1 else 7),3,some .replacement,debt e p) := by
  cases e <;> cases p <;> cases prior <;> cases bad <;> rfl

def flags (bad : List Nat) (sep : Option Bool) :=
  ((packageCase false false false bad sep).assess last last).map fun d =>
    (d.moves 102,d.moves 101,d.voidFor 102,d.voidFor 101)

theorem comparison :
    flags [101] none = BookPackage.flags ["работы"] none 20 24 ∧
    flags [101] (some true) = BookPackage.flags ["работы"] (some true) 20 24 ∧
    flags [102] (some true) = BookPackage.flags ["цена"] (some true) 20 24 ∧
    flags [101,102] (some true) = BookPackage.flags ["цена","работы"] (some true) 20 24 := by
  obtain ⟨a,_,b,c,d⟩ := BookPackage.casesOfWork
  rw [a,b,c,d]
  refine ⟨?_,?_,?_,?_⟩ <;> rfl

theorem withheld :
    positions false false false [102] none = .ok (some 1,3,some .originalOnly,1) ∧
    ((packageCase false false false [102] (some true)).assess ⟨50,5⟩ ⟨50,5⟩).map
      Decision.status = .error .severabilityEvidence := by
  constructor <;> rfl

end Obligations.Audit.BookPackageCuts
