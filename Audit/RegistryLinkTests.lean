import Audit.RegistryLinkJoint
import Audit.SettlementExtensionTests

namespace Obligations.Audit.RegistryLinkTests
open RegistryLinks SettlementPaths SettlementSearchTests SettlementExtensionTests
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def menu (b : Basis) (debt : Nat) (i : Topic) :=
  RegistryBranches.lines (uses b debt 10 i) date (seed b debt 10 date (by decide) i)

def missing (b : Basis) (debt : Nat) : Option (Link Topic Field × Option (Option Nat) × Option (Option Nat)) :=
  (audit (menu b debt) ids keys []).map fun p =>
    (p.2,p.1 .basis .opening,p.1 .distribution .opening)

theorem mismatch :
    missing flexible 50 = some ((.basis,.distribution,.opening),some (some 90),some (some 50)) ∧
    missing determined 50 = none ∧
    missing (fine (penalty 1 0) .bookGap) 0 =
      some ((.basis,.distribution,.opening),some none,some (some 0)) := ⟨rfl,rfl,rfl⟩

theorem reduced :
    reduce (menu flexible 50) ids keys = [(.distribution,.basis,.opening)] ∧
    reduce (menu determined 50) ids keys = [] := by decide

theorem preserves (domain : Date → Prop) :
    adequate (uses flexible 50 10) domain date [(.distribution,.basis,.opening)] := by
  apply (precise _ _ _ (seed flexible 50 10 date (by decide)) ids keys _
    (by intro i; cases i <;> decide) (by intro k; cases k <;> decide)
    (valid flexible 50 10 date ⟨by decide,trivial⟩) (fun _ => none)).mp
  change audit (menu flexible 50) ids keys _ = none
  exact Option.eq_none_of_isNone (by decide)

def joint (n : Nat) :=
  RegistryLinks.solve ids keys (uses flexible n 10) date (seed flexible n 10 date (by decide))

theorem nonvacuous :
    joint 50 = true ∧ joint 90 = true ∧ joint 70 = false ∧
    RegistryLinks.feasible (menu flexible 70) ids [] = true := by decide

end Obligations.Audit.RegistryLinkTests
