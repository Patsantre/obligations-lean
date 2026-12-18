import Audit.BookPackageCutsFile
namespace Obligations.Audit.BookPackageCuts
open BookPaperCuts BookIncomingCuts
open BookAssetCuts (last)
open BookPriceCuts (debt)
open BookAssentCuts (Item)
open Surety (Moment)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option quotPrecheck false

open DebtAssumption (SetoffReview)

def applyOffset (prior bad : Bool) (n : Nat) : Option SetoffReview := do
  let (some holder,q,some .replacement,b) ←
    (positions false false prior (defects bad) (some true)).toOption | none
  if b != 1 || (holder != 1 && holder != 7) then none
  else ((file false false prior).setoff 7 (counter holder q) n true last last).toOption

variable (prior bad : Bool) (n : Nat)
theorem applyRule :
    applyOffset prior bad n = (offset false false prior (!bad) 3 n).toOption := by
  unfold applyOffset
  rw [inventory]
  cases bad <;> rfl

theorem cash (x y : Nat) :
    applyOffset prior bad n =
      some ⟨if bad then .belongsToAnother else .ownClaim,x,y⟩ ↔
    x = (if !bad && n > 0 then 0 else 1) ∧ y = x+2 := by
  rw [applyRule,payments]
  cases bad <;> simp [Except.toOption,used,debt] <;> (try split) <;> omega

theorem single :
    offset false false prior false 3 n = .ok ⟨.belongsToAnother,1,3⟩ := by
  rw [payments]
  rfl

end Obligations.Audit.BookPackageCuts
