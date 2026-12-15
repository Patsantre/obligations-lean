import Audit.BookDischargeTable
namespace Obligations.Audit.BookDischarge
open Surety Surety.Deadline Surety.Change
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def one : Line := ⟨.all 100,[],[.all 40],20⟩
def early : Line := ⟨.all 100,[],[.all 40,⟨40,90⟩],0⟩
def late : Line := ⟨.all 80,[],[.all 0,.all 12],12⟩

theorem gaps :
    resolveFiledPrincipal 100 0 0 40 = .error .simultaneousEvents ∧
    quantity one 0 = 0 ∧ quantity one 1 = 40 ∧ together 1 [one] = false ∧
    together 2 [early] = true ∧ together 2 [late] = true ∧ together 2 [early,late] = false ∧
    together 2 [{early with expected := 90},late] = true := by
  refine ⟨rfl,?_⟩
  decide

theorem repeated_changes :
    series 100 120 [200,150] = 100 ∧ amend 200 120 150 = 150 ∧
    series 100 120 [200,110] = 110 ∧ series 100 120 [90,130] = 90 := by decide

def transfer (d : Nat) : Change.Transfer Nat :=
  { successor := 2, effectiveOn := 3, notice := some ⟨4,6,by decide⟩,
    expressConsent := some (2,d) }

theorem succession_cases :
    ((Succession.debtTransfer (transfer 6)).atDay 1 7).standing = .continues ∧
    ((Succession.debtTransfer (transfer 7)).atDay 1 6).standing = .awaitingConsent ∧
    ((Succession.debtTransfer (transfer 7)).atDay 1 7).standing = .ended ∧
    ((Succession.death 3 ⟨2,40,0⟩ true).atDay 1 4).standing = .continues ∧
    ((Succession.reorganization 3 2).atDay 1 4).standing = .continues := by decide

def feb : Date := ⟨2024,2,29,by decide⟩
def jan : Date := ⟨2024,1,1,by decide⟩

theorem dates :
    window {} jan (.dated feb) .absent = ⟨.annual,(Date.mk 2025 2 28 (by decide)).serial⟩ ∧
    window {} jan .undeterminedOrOnDemand .absent =
      ⟨.biennial,(Date.mk 2026 1 1 (by decide)).serial⟩ := by decide

end Obligations.Audit.BookDischarge
