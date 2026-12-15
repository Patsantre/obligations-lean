import Audit.BookCostRegisterStable
namespace Obligations.Audit.BookCostRegister
open BookChoiceGroups PerformanceCosts
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def base : Version := fun _ _ => none
def assigned (i : Item) : Version
  | j,.contract => if i = j then some .creditor else none
  | _,_ => none
def dispute : Version
  | .bank,.custom => some .debtor
  | i,s => assigned .bank i s

def sample (v : Version) : Case := (BookPactRegister.one,v)
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Ledger" => shared part objected intact yes seq 15 (exampleFile 6) none Bill single [] []

theorem examples105 :
    Ledger (sample base) [] true (12,15) ∧
    ¬ Ledger (sample dispute) [] false (0,0) ∧
    Ledger (sample (assigned .bank)) [sample (assigned .delivery)] false (9,18) ∧
    ¬ Ledger (sample (assigned .bank)) [sample (assigned .delivery)] true (9,18) ∧
    ¬ Ledger (sample (assigned .bank)) [sample (assigned .delivery)] false (10,18) ∧
    ¬ Ledger (sample base) [sample (assigned .materials)] true (0,0) := by
  simp only [← decision105]
  decide

end Obligations.Audit.BookCostRegister
