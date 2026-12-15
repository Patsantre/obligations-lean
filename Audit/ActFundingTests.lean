import Audit.ActFundingJoint
import Audit.ActPaymentModelTests

namespace Obligations.Audit.ActFundingTests
open Consistency Composition ActPaymentModel ActFunding ArchiveChangeTests ArchiveCalendar
open CourtArchiveRealization Damages
open ArchiveDecisionTests (early later)

def target (b : Bool) : Ref String String :=
  ⟨if b then "поставка" else "второй договор","товар","просрочка","Д","К",⟨1,0⟩⟩

def row (b : Bool) : Receipt String String :=
  ⟨target b,"платёж","рубль",⟨3,0⟩,⟨3,0⟩,if b then .paidDamages else .paidPenalty,if b then 4 else 6⟩

def src (b : Bool) : Source String String :=
  ⟨{base.hearing with ref := target b},{base.terms with ref := target b},
    {base.file with ref := target b,receipts := [row b]}⟩

def pair : Case String String Bool Bool :=
  ⟨⟨src,fun _ => [],fun _ t => if t then later else early⟩,⟨4,0⟩,⟨4,0⟩,()⟩

def route (j : Nat) := decide (j ≠ 0)
abbrev Transfer := Wire String String Nat
def wire : Transfer :=
  ⟨"общий","рубль",⟨3,0⟩,⟨3,0⟩,10,[⟨0,row false⟩,⟨1,row true⟩]⟩

theorem ok : sound route pair [wire] := by
  refine ⟨⟨rfl,?_⟩,rfl,?_,rfl,?_⟩
  · intro i
    refine ⟨⟨rfl,rfl,?_⟩,?_⟩
    · intro t
      apply (ArchiveInputs.check_iff ..).mp
      cases i <;> cases t <;> rfl
    · intro t
      cases t <;> exact ⟨rfl,rfl⟩
  · intro i t
    cases i <;> cases t <;> rfl
  · intro i j h
    revert h; cases i <;> cases j <;> decide

theorem exists_pair : ∃ out, Witness (ActFunding.model route [wire] Bool) pair out :=
  ActFunding.joint route [wire] pair ok

theorem totals :
    funded route pair [wire] true false = 0 ∧ funded route pair [wire] false false = 0 ∧
    funded route pair [wire] true true = 4 ∧ funded route pair [wire] false true = 6 ∧
    casesOf route [1,2,0,1] = [false,true] := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem failures :
    check route pair [{wire with amount := 9}] = false ∧
    check route pair [wire,wire] = false ∧
    check route pair [{wire with unit := "евро"}] = false ∧
    balanced route pair [] true true = false ∧
    balanced route pair [{wire with amount := 14,parts := ⟨2,row true⟩ :: wire.parts}] true true = false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.ActFundingTests
