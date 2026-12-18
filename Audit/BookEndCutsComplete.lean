import Audit.BookEndCutsInverse
import Audit.BookEndCutsCases
namespace Obligations.Audit.BookEndCuts
open Discharge BookPaper
open PersonalLiquidationConsistency (Sequence)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable (part objected intact yes : Bool) (seq : Sequence)
variable (left paid x y cut : Nat) (reg divisible : Bool)

open BookPointLoss (status outcome no)
local notation "At" => shared part objected intact yes seq

theorem boundary105 (u : Confusion.Union Nat) (a b c : Option Bool) :
    (accept left paid x y cut reg divisible = true ↔ At left paid x y cut reg divisible) ∧
    (At left paid x y cut reg divisible → ∃ r, r ≤ 100 ∧ residual papers r = left ∧
      BookSecondary.remainder 550 200 150 (r+25) = left ∧
      ∀ j, j ≤ 100 → residual papers j = left → j = r) ∧
    chronology ∧
    (BookUnion.after u 10 = BookUnion.after u 20 ↔
      (10 ∈ u.predecessors ∨ 10 = u.successor) ∧ (20 ∈ u.predecessors ∨ 20 = u.successor)) ∧
    (alternatives a b c ↔ some true ∈ [a,b] ∧ c = some true) ∧
    status BookPointLoss.yes = .ok (true,false) ∧ status no = .ok (false,false) ∧
    outcome BookPointLoss.yes = .ok .retainedForWrongdoing ∧ outcome no = .ok .extinguished ∧
    outcome .pending = .error (.factNeeded "ban") ∧
    BookEdict.status (some true) a b = .ok .prohibitionLifted :=
  ⟨decision105 ..,inverse105 part objected intact yes seq left paid x y cut reg divisible,
   records,sides u,branches a b c,risks a b⟩

end Obligations.Audit.BookEndCuts
