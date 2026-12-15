import Audit.StageLinks

namespace Obligations.Audit.StageRead
open Setoff Discharge
open Surety (Moment)
open Damages (Issue)
variable {P : Type} [DecidableEq P]
variable (seen : Moment) {base : Book String P}

def Readable (k : Target String P) (b : Book String P) :=
  ∃ (c : Delay.Case String P) (p : Subsidiary.Portion) (v : Delay.Position),
    b.history k seen seen = .ok c ∧ c.position p seen seen = .ok v

theorem chain (k : Target String P) (xs : List (Stage P)) (w z : Working base seen)
    (all : ∀ s ∈ xs, s.notice.passive.target = k ∧ s.decision = seen)
    (run : PostedInSequence seen xs w z) : w = z ∨ Readable seen k z.book := by
  induction xs generalizing w with
  | nil => exact .inl run
  | cons s xs ih =>
    obtain ⟨eq,date⟩ := all s (.head _)
    obtain ⟨next,h,_,tail⟩ := run
    rcases ih next (fun a m => all a (.tail _ m)) tail with rfl | valid
    · rcases StageLinks.growth seen s w next h with rfl | ⟨_,_,_,_,_,⟨c,v,history,pos⟩,_⟩
      · exact .inl rfl
      rw [eq,date] at history
      rw [date] at pos
      exact .inr ⟨c,_,v,history,pos⟩
    exact .inr valid

theorem replay (k : Target String P) (b : Book String P) (n : Notice P)
    (xs : List (Stage P)) (o : Result P)
    (all : ∀ s ∈ xs, s.notice.passive.target = k ∧ s.decision = seen)
    (run : ReplayedInOrder b [n] seen xs o) (used : o.entries ≠ []) : Readable seen k o.book := by
  obtain ⟨last,h,rfl⟩ := run
  rcases chain seen k xs _ last all h with rfl | valid
  · exact False.elim (used rfl)
  exact valid

end Obligations.Audit.StageRead
