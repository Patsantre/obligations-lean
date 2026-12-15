import Audit.BookPackagePartition
namespace Obligations.Audit.BookPackage
open ContractTransfer
open Surety (Moment)
variable {K P I : Type} [DecidableEq K] [DecidableEq P]

open ContractTransferExamples (construction)
def exampleCase (terms : List String) (sep : Option Bool) : Case String String String :=
  let r := construction.agreement.ref
  {construction with invalid := terms.map (fun x => ⟨r,x,⟨18,0⟩⟩)
                     severability := sep.map (fun b => ⟨r,terms,.decided b ⟨22,0⟩⟩)}

def flags (terms : List String) (sep : Option Bool) (atDay known : Nat) :=
  ((exampleCase terms sep).assess ⟨atDay,12⟩ ⟨known,12⟩).map
    fun d => (d.moves "цена",d.moves "работы",d.voidFor "цена",d.voidFor "работы")

set_option maxRecDepth 8192
theorem casesOfWork : flags ["работы"] none 20 24 = .ok (false,false,true,true) ∧
    flags ["работы"] (some true) 20 20 = .error .severabilityEvidence ∧
    flags ["работы"] (some true) 20 24 = .ok (true,false,false,true) ∧
    flags ["цена"] (some true) 20 24 = .ok (false,true,true,false) ∧
    flags ["цена","работы"] (some true) 20 24 = .ok (false,false,true,true) := by
  repeat' first | rfl | apply And.intro
theorem waiting : flags [] none 8 8 = .ok (false,false,false,false) ∧
    flags [] none 10 10 = .ok (true,true,false,false) := by constructor <;> rfl

end Obligations.Audit.BookPackage
