import Audit.BookCellQuery
namespace Obligations.Audit.BookCell
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity BookApportion
open BookSync (history freeze key file)
open BookPrior (earlier)

def tiny (a b : Option Nat) : Book :=
  [{left a with body := {(left a).body with eligible := 3}},
   {right b with body := {(right b).body with eligible := 3}}]

def smallTest (x y : Nat) (a b : Option Nat) (w : Policy) :=
  inspectPhase (fun _ => two x y 0 0) (fun _ => w)
    (fun _ => ⟨"поставка","фонд",x+y,0⟩) (fun _ => (two x y 0 0).face) (tiny a b) (tiny a b)

def skipA : Policy := fun k _ n => decide (k ≠ "A" ∨ n = 0)

theorem invalid :
    smallTest 0 4 none (some 4) (free "") = false ∧
    smallTest 0 4 none (some 3) (free "") = true := by decide

theorem reassign :
    smallTest 1 2 none none skipA = true ∧
    smallTest 1 2 (some 3) none skipA = false ∧
    smallTest 1 2 none (some 3) skipA = true ∧
    smallTest 1 2 none (some 2) skipA = false := by decide

def valuesAt (x y : Nat) :=
  options105 (BookCaseKey.second 15) (freeze false) key file history 20 notes (ledger 50)
    archive (fun _ => sample) free (minimum x y) (left (some 140)) "I" [()]

theorem sample_values (x y n : Nat) :
    n ∈ valuesAt x y ↔ 10 ≤ n ∧ n ≤ 110 ∧ x ≤ n ∧ y ≤ 110 - n := by
  have m : left (some 140) ∈ compact current := by unfold current; rw [canonical]; exact .head _
  have e := options_exact (BookCaseKey.second 15) (freeze false) key file history 20 notes (ledger 50)
    archive (fun _ => sample) free (minimum x y) (left (some 140)) "I" n (BookSemantic.nonempty .author)
    [()] (by intros; simp) m (.head _)
  refine e.trans ((scenario_exact free (minimum x y) n).trans ?_)
  simp [allowed,free,minimum,show "B" ≠ "A" by decide,show "II" ≠ "I" by decide]

end Obligations.Audit.BookCell
