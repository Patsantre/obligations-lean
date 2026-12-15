import Audit.GuaranteeViewCopies

namespace Obligations.Audit.GuaranteeViewTests
open Consistency Composition GuaranteeViews SettlementPaths
open GuaranteeResponseConsistency.Liability (Account)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def file (paid : Nat) : Account := ⟨100,0,0,some 60,.unresolved,paid⟩
def date : Date := ⟨(),⟨12,0⟩,⟨14,0⟩,()⟩

def answer (paid gross net : Nat) :=
  (run (file paid) gross net date rfl).map fun out =>
    (out.1 false,out.1 true,out.2 .source)

theorem calculated :
    answer 10 60 90 = none ∧ answer 10 100 50 = none ∧
    answer 10 60 50 = some (60,50,some (60,50)) ∧
    answer 10 100 90 = some (100,90,some (100,90)) ∧
    answer 110 60 0 = some (60,0,some (60,0)) ∧
    answer 110 100 0 = some (100,0,some (100,0)) ∧
    answer 110 80 0 = none := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem mismatch (a : Date) (ok : clock a) :
    (∃ out, Witness (independent (file 10) 60 90) a out) ∧
    ¬ ∃ out, Witness (combined (file 10) 60 90) a out := by
  refine ⟨(separate _ _ _ a ok).mpr ⟨⟨false,rfl⟩,⟨true,rfl⟩⟩,?_⟩
  intro hit
  have wrong := ((bridge _ _ _ a ok).mp hit).2
  contradiction

theorem both (paid : Nat) :
    JointlyRealizable (combined (file paid) 60 (60 - paid)) ∧
    JointlyRealizable (combined (file paid) 100 (100 - paid)) :=
  ⟨(GuaranteeViews.universal ..).mpr ⟨false,rfl⟩,(GuaranteeViews.universal ..).mpr ⟨true,rfl⟩⟩

end Obligations.Audit.GuaranteeViewTests
