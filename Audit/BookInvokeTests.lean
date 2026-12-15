import Audit.BookInvokeBoth
namespace Obligations.Audit.BookInvoke
open DebtAssumption
open Surety (Moment)
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]

def file (amount : Nat) (clause : Clause) : File Nat Nat Nat :=
  let a := {BookIncoming.deal ⟨true,true,true⟩ none with signers := .creditorAndIncoming, clause}
  { agreement := a, facts := BookIncoming.direct a ⟨2,0⟩ ⟨10,0⟩ none
    debt := {contract := 1, claim := ⟨2,6,5,8,amount,true,.ordinary⟩,
             exercise := {maturity := .fixed ⟨1,1,by decide⟩}, time := ⟨0,0⟩, through := ⟨10,0⟩} }

def test (amount owner quantity n : Nat) :=
  (file amount .release).setoff 7 ⟨3,5,owner,8,quantity,true,.ordinary⟩ n true ⟨4,0⟩ ⟨4,0⟩

def argue (b : Basis Nat) (day : Nat) :=
  (file 100 .release).canInvoke 7 ⟨1,2,5,⟨day,0⟩,b⟩ ⟨4,0⟩ ⟨4,0⟩

theorem exampleClaims :
    argue .common 2 = .ok true ∧ test 100 6 80 70 = .ok ⟨.belongsToAnother,100,80⟩ ∧
    test 100 7 80 70 = .ok ⟨.ownClaim,30,10⟩ := by
  repeat' first | rfl | apply And.intro

theorem distinction : argue (.individual 6) 1 = .ok true ∧
    argue (.individual 6) 2 = .ok false ∧ argue .unpaidForAssumption 1 = .ok false := by
  repeat' first | rfl | apply And.intro

end Obligations.Audit.BookInvoke
