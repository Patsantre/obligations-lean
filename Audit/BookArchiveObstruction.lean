import Audit.BookArchiveOutcome
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

open Versions
variable (src : I → Source P r) (fixed : I → Prop) (edge : Portfolio.Links I)
  (scope : (I → Lawsuits String P) → Prop)

def courtConflict := ∃ i j, courtRef (src i) = courtRef (src j) ∧
  ¬ ∃ x, permitted src fixed i x ∧ permitted src fixed j x

def bankConflict := ∃ i j n m, question src i = question src j ∧
  (src i).difference = some n ∧ (src j).difference = some m ∧
  n + (fee (src i) : Int) ≠ m + (fee (src j) : Int)

def paymentConflict :=
  ∃ x z, Joined (augmented (copies (books src) scope) (within edge scope) (localHistory scope)) x z ∧
    (planOf (books src z.1.2)).high (localHistory scope z.1) z.2 <
    (planOf (books src x.1.2)).low (localHistory scope x.1) x.2

theorem obstruction105 (made : ∀ i, Produced B (src i)) (live : ∃ h, scope h) :
    ¬ solution src fixed edge scope B ↔
      (courtConflict src fixed ∨ bankConflict src) ∨ paymentConflict src edge scope := by
  rw [solution_exact src fixed edge scope made live]
  have split (p q : Prop) : ¬ (p ∧ q) ↔ ¬ p ∨ ¬ q := by
    by_cases h : p <;> simp [h]
  rw [split,split]
  simp only [overlap,sameParts,worldRanges,Portfolio.consistent,overlaps,
    Classical.not_imp,Classical.not_forall,courtConflict,bankConflict,paymentConflict,
    Portfolio.upper,Portfolio.lower,copies,Nat.not_le,ne_eq]

end Obligations.Audit.BookFill.ArchiveIntake
