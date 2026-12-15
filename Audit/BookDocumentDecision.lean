import Audit.BookDocumentBridge
namespace Obligations.Audit.BookFill.ChargeTests
open Consistency Composition BookReadings BookChronology Identity Documents
open BookBankGap (unresolved)
variable {I : Type} [DecidableEq I] (file : BookBankGap.Case) (gap : I → Option Int)
  (ready : ∀ i, bankOK file (gap i) = true) (link : I → I → Topic → Bool)

def supplied (i : I) : Inputs := ⟨some 16,file,gap i⟩

noncomputable def bookAt (i : I) := planned file (gap i) (ready i)

theorem decide_book (ids : List I) (cover : ∀ i, i ∈ ids) :
    solve (supplied file gap) link ids ≠ none ↔
      JointlyRealizable (together105 (bookAt file gap ready) (fun i j k => link i j k = true)) := by
  apply solve105 (supplied file gap) link ids cover (bookAt file gap ready)
    (fun i j k => link i j k = true) (fun i => planned_exact file (gap i) (ready i))
  · exact ⟨fun _ _ _ => Eq.refl limited,fun _ _ _ =>
      ⟨Eq.refl (receive cappedOut 5 partialSale).file,Eq.refl limited.demand,Eq.refl limited.imputation,rfl⟩⟩
  intro i j k
  refine ⟨fun test => ⟨test,?_⟩,And.left⟩
  cases k
  · exact (penalty_input file (gap i) (ready i)).trans (penalty_input file (gap j) (ready j)).symm
  · exact (planned_exact file (gap i) (ready i)).source.trans (planned_exact file (gap j) (ready j)).source.symm
  exact (fee_input file (gap i) (ready i)).trans (fee_input file (gap j) (ready j)).symm

def offsets : Bool → Option Int
  | false => some (-3)
  | true => some (-11)

theorem ready_both (i) : bankOK unresolved (offsets i) = true := by cases i <;> decide

def joinAll (_ _ : Bool) (_ : Topic) := true
def joinLoss (i j : Bool) (k : Topic) := k != .liability || i == j

def view (ties : Bool → Bool → Topic → Bool) :=
  (solve (supplied unresolved offsets) ties [false,true]).map fun y => (y false,y true)

theorem both_solutions : view joinLoss = some (⟨0,4,3⟩,⟨0,12,11⟩) := by decide
theorem no_joint_fee : view joinAll = none := by decide

private theorem coversBool (i : Bool) : i ∈ [false,true] := by cases i <;> simp

theorem two_branches :
    let ds := bookAt unresolved offsets ready_both
    JointlyRealizable (together105 ds (fun i j k => joinLoss i j k = true)) ∧
    ¬ JointlyRealizable (together105 ds (fun i j k => joinAll i j k = true)) := by
  constructor
  · apply (decide_book unresolved offsets ready_both joinLoss _ coversBool).mp
    intro bad
    have eq := both_solutions
    unfold view at eq
    rw [bad] at eq
    contradiction
  intro bad
  have found := (decide_book unresolved offsets ready_both joinAll _ coversBool).mpr bad
  have eq := no_joint_fee
  unfold view at eq
  cases h : solve (supplied unresolved offsets) joinAll [false,true] with
  | none => exact found h
  | some _ => rw [h] at eq; contradiction

end Obligations.Audit.BookFill.ChargeTests
