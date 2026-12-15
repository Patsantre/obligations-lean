import Audit.BookOrderForced
import Audit.BookOrderTests
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]

open ChargeTests BookSanctionTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable (delta : Observed)

def audit (same first : Bool) :=
  status (details (eventFile policy delta same first).journal (receipts same) one indexOf) [()] 2

theorem extracted :
    audit delta true true = .before ∧ audit delta true false = .after ∧
    audit delta false true = .unrelated ∧ audit delta false false = .unrelated :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem unique (first : Bool) (f : Nat → Bool)
    (h : confirms (eventFile policy delta true first).journal (receipts true) raw Lot.id f) :
    f 2 = first := by
  rw [read_back _ _ _ _ _ _ (reads delta true first)] at h
  let obs := observed raw Lot.id (⟨limited,reportAt true,if true && first then 1200 else 300⟩ : Parsed String)
  have eq : amount obs (fun _ => f 2) = obs.gross := by
    refine (local_amount obs _ f ?_).trans h
    intro k m
    change k ∈ [2] at m
    rw [show k = 2 by simpa using m]
  cases a : f 2 <;> rw [a] at eq <;> cases first <;> first | rfl | exact False.elim ((by decide : (300 : Nat) ≠ 1200) eq) | exact False.elim ((by decide : (1200 : Nat) ≠ 300) eq)
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
