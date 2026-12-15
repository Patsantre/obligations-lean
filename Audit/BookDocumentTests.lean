import Audit.BookDocumentFee
namespace Obligations.Audit.BookFill.ChargeTests
open Consistency Composition BookReadings BookChronology Identity Documents
open BookBankGap (unresolved)
variable {I : Type} (file : BookBankGap.Case) (gap : I → Option Int)
  (ready : ∀ i, bankOK file (gap i) = true) (link : I → I → Topic → Bool)

theorem same_record {Doc : Type} (key : I → Doc) :
    JointlyRealizable (together105 (bookAt file gap ready) (oneRecord key)) ↔
      ∀ i j n m, key i = key j → gap i = some n → gap j = some m → n = m := by
  have facts : consistentFacts (bookAt file gap ready) (fun _ => []) :=
    ⟨fun _ _ _ => Eq.refl limited,fun _ _ _ =>
      ⟨Eq.refl (receive cappedOut 5 partialSale).file,Eq.refl limited.demand,Eq.refl limited.imputation,rfl⟩⟩
  have test := Documents.record_exact (supplied file gap) key (bookAt file gap ready)
    (fun i => planned_exact file (gap i) (ready i)) facts (fun _ _ _ => rfl)
    (fun i j _ => (fee_input file (gap i) (ready i)).trans (fee_input file (gap j) (ready j)).symm)
  exact test.trans (and_iff_right (fun _ _ _ _ => rfl))

def incomplete (i : Nat) : Option Int := if i = 0 then some (-11) else none

theorem gaps_ok (i) : bankOK unresolved (incomplete i) = true := by
  unfold incomplete
  split <;> decide

theorem partial_archive :
    JointlyRealizable (together105 (bookAt unresolved incomplete gaps_ok) (oneRecord (fun _ => ()))) := by
  apply (same_record ..).mpr
  intro i j n m _ hi hj
  unfold incomplete at hi hj
  split at hi <;> split at hj <;> first | contradiction | exact Option.some.inj (hi.symm.trans hj)

def missingFirst (i : Bool) : Option Int := if i then some (-11) else none

theorem late_constraint :
    (solve (supplied unresolved missingFirst) joinAll [false,true]).map (fun x => (x false,x true)) =
      some (⟨0,12,11⟩,⟨0,12,11⟩) := by decide

theorem invalid_interval :
    solve (fun _ : Bool => (⟨none,unresolved,some (-6)⟩ : Inputs)) joinAll [false,true] = none := by
  rfl

theorem penalty_mismatch :
    solve (fun i : Bool => (⟨if i then some 20 else some 16,unresolved,none⟩ : Inputs))
      joinAll [false,true] = none := by rfl

end Obligations.Audit.BookFill.ChargeTests
