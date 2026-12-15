import Audit.BookPactRegisterFuture
namespace Obligations.Audit.BookPactRegister
open BookRanks BookPrioritySheet BookChoiceGroups
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def bank (id : Nat) (who : String) (big : Bool) : Bank :=
  ⟨id,"Д","RUB",who,⟨2,2,if big then 2 else 1,0,by decide,by cases big <;> decide,Nat.zero_le _⟩⟩

def candidate (l r : Bool) : Case :=
  ((clear,BookNamedBond.reference .writtenAgreement 0),
    ⟨[bank 2 "А" l,bank 3 "Б" r],false,false,fun _ => false⟩)

def one := candidate false true
def two := candidate true false
def extra (c : Case) (more : Bank) : Case := (c.1,{c.2 with extra := more :: c.2.extra})
def signature (c : Case) : Case := (c.1,{c.2 with signed := true})
def aim (c : Case) (w : String) : Case := (c.1,{c.2 with aimed := fun k => k == w})

variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Ledger" => shared part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
local notation "Pay" => continued part objected intact yes seq 15 (exampleFile 6) none Bill single [] []

theorem swapped105 :
    Ledger one [two] false ∧ ¬ Ledger one [two] true ∧
    Pay one [two] false [("А",1),("Б",1),("К",2)] ∧
    ¬ Pay one [two] false [("А",1),("А",1)] ∧
    Pay two [] true [("А",2)] ∧ ¬ Pay one [] true [("А",2)] := by
  simp only [← post105,← decision105]
  decide

theorem parties105 :
    Ledger one [notify true one,aim one "Д"] true ∧
    Ledger one [aim one "К"] false ∧ ¬ Ledger one [aim one "К"] true ∧
    ¬ Ledger (signature one) [] false ∧
    ¬ Ledger (candidate true true) [] true ∧
    ¬ Ledger (extra (candidate false false) (bank 2 "В" false)) [] false ∧
    Ledger (extra (candidate false false) (bank 4 "А" false)) [] true ∧
    ¬ Pay one [] false [("Д",1)] := by
  simp only [← post105,← decision105]
  decide

end Obligations.Audit.BookPactRegister
