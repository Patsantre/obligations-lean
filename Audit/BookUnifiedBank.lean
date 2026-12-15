import Audit.BookWindupTests
import Audit.BookCoercionTests
namespace Obligations.Audit.BookUnified
open BookBeneficiary BookCashBankTests BookBankGap
open PersonalLiquidationConsistency (Sequence)
open IndependentGuarantee.BeneficiaryLiability (Shares)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def ledger105 := L over
def burden (delta : Int) := (50 - delta).toNat
def dossier (xs : List Point) (delta : Int) : BookBridge.Case :=
  ⟨ledger105.contract.paid,BookBank.charged ledger105,ledger105.contract.consent,
    actual.loss.loss,xs,burden delta⟩

def contribution := BookBank.reimburse ledger105

theorem numbers : contribution = 420 ∧ BookBank.borne ledger105 = 30 ∧
    BookBank.charged ledger105 = 400 ∧ actual.loss.loss = 50 := by exact ⟨rfl,rfl,rfl,rfl⟩

theorem shares105 (d : Int) (lo' : 0 ≤ d) (hi' : d ≤ 30) :
    BookBankGap.fits actual (some d) (assigned 50 (burden d)) (result actual false) := by
  have hd : (d.toNat : Int) = d := Int.toNat_of_nonneg lo'
  have hb : ((50-d).toNat : Int) = 50-d := Int.toNat_of_nonneg (by omega)
  refine ⟨?_,(endpoints ..).mpr ⟨false,rfl⟩,?_⟩
  · have h := realize actual d.toNat (by change 0 ≤ _; omega) (by change _ ≤ 30; omega)
    have eq : distribute actual d.toNat = assigned 50 (burden d) := by
      change Shares.mk d.toNat (min 420 (50-d.toNat)) (50-d.toNat-min 420 (50-d.toNat)) =
        Shares.mk (50-burden d) (burden d) 0
      unfold burden
      congr 1 <;> omega
    exact eq ▸ h.1
  · intro x hx
    cases hx
    change ((50-burden d : Nat) : Int) - 0 = d
    unfold burden
    omega
end Obligations.Audit.BookUnified
