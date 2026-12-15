import Audit.BookSharedMatrixCross
namespace Obligations.Audit.BookSharedMatrix
open BookMatrix PluralObligation BookChoiceGroups
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option quotPrecheck false

def debtors : Vector 2 := fun i => if i = 0 then 9 else 11
def creditors : Vector 3 := fun i => if i = 0 then 6 else 7
def base : Facts := ⟨some false,BookJointBasis.ordinary,BookJointBasis.ordinary⟩
def paidTo (j : Fin 3) (k : Nat) : Matrix 2 3 :=
  fun a b => if a = 0 ∧ b = j then k else 0

def record (j : Fin 3) (k : Nat) (q : Facts := base) : Entry 2 3 :=
  ⟨BookElectionCourse.varying,q,paidTo j k⟩
def one := record 0 4
def two := record 1 4
def three := record 2 4
def last := record 2 1
def split := record 0 4 splitTrade

def openTrade : Facts := {base with debt := BookJointBasis.trade none}
def noException : Facts := {base with debt := {unknown with exception := some false}}
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => fun x xs => shared part objected intact yes seq 15 (exampleFile 6)
  none Bill single [] [] x xs true (12,15) none (some 2) 2 debtors creditors
local notation "Qualified" => fun x xs l t => qualify 15 (exampleFile 6) none Bill single [] []
  x xs true (12,15) none (some 2) 2 debtors l t

theorem examples105 :
    (Sheet) one [two] ∧ (Sheet) one [three] ∧ (Sheet) two [three] ∧
    ¬ (Sheet) one [two,three] ∧ (Sheet) one [two,last] ∧
    determined debtors creditors [one.paid,two.paid] = false ∧
    determined debtors creditors [one.paid,two.paid,last.paid] = true ∧
    (Qualified) split [] .several .solidary = true ∧
    (Qualified) (record 0 4 openTrade) [] .several .several = true ∧
    (Qualified) (record 1 4 noException) [] .several .several = true ∧
    (Qualified) (record 0 4 openTrade) [record 1 4 noException] .solidary .several = true ∧
    ¬ (Sheet) (record 0 4 openTrade) [record 1 4 noException] ∧
    ¬ shared part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
      one [two] true (12,15) none (some 3) 3 debtors creditors := by
  simp only [← decision105]
  decide

theorem boundary105 :
    ¬ (Sheet) one [two,three] ∧ ¬ (Sheet) split [] ∧
    (∀ z, common debtors creditors [one.paid,two.paid,last.paid] z →
      z = make debtors creditors [one.paid,two.paid,last.paid]) ∧
    (∃ z, common debtors creditors [one.paid,two.paid] z ∧ diff z one.paid 0 0 = 1) ∧
    (∃ z, common debtors creditors [one.paid,two.paid] z ∧ diff z one.paid 0 0 = 0) := by
  obtain ⟨ab,_,_,no,yesLast,_,forced,_⟩ := examples105 part objected intact yes seq
  have rule := exception105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
    split [] true (12,15) none (some 2) 2 debtors creditors (List.mem_map.mpr ⟨split,by simp,rfl⟩)
  have witness := witness105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
    one [two,last] true (12,15) none (some 2) 2 debtors creditors yesLast one (by simp)
  have value := balance105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
    one [two] true (12,15) none (some 2) 2 debtors creditors ab one (by simp) 0 0
  exact ⟨no,rule.1,witness.2.2.2.mp forced,(value 1).mpr (by unfold BookMatrix.allowed;decide),
    (value 0).mpr (by unfold BookMatrix.allowed;decide)⟩

end Obligations.Audit.BookSharedMatrix
