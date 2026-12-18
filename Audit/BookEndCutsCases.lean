import Audit.BookEndCutsFile
namespace Obligations.Audit.BookEndCuts
open Discharge BookPaper
open PersonalLiquidationConsistency (Sequence)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option quotPrecheck false

open BookPointLoss
open BookWindup (readEntry)

def alternatives (a b c : Option Bool) :=
  BookImpossible.admit a b c = some true ∧
  BookMortal.fate .creditor 20 a b = .ok .personallyEnded ∧
  readEntry .liquidation c none = .ok true

theorem branches (a b c : Option Bool) :
    alternatives a b c ↔ some true ∈ [a,b] ∧ c = some true := by
  rw [alternatives,BookImpossible.alternatives,← BookMortal.flip,BookMortal.dual,
    BookWindup.shared,BookWindup.distinction]
  by_cases h : some true ∈ [a,b]
  · cases c with
    | none => simp [h]
    | some v => cases v <;> simp [h]
  · by_cases i : none ∈ [a,b] <;> simp [h,i]

theorem risks (a b : Option Bool) :
    status yes = .ok (true,false) ∧ status no = .ok (false,false) ∧
    outcome yes = .ok .retainedForWrongdoing ∧ outcome no = .ok .extinguished ∧
    outcome .pending = .error (.factNeeded "ban") ∧
    BookEdict.status (some true) a b = .ok .prohibitionLifted :=
  ⟨risk.1,risk.2,retained.1,retained.2.1,retained.2.2,BookEdict.lifted a b⟩

end Obligations.Audit.BookEndCuts
