import Obligations.Setoff
import Audit.PositiveParts

namespace Obligations.Audit.PackingInvariant
open Setoff PositiveParts
open Subsidiary (Portion)
variable {S E : Type} (inv : S → Prop)

private theorem rest (x : Portion) (xs : List Portion) (n : Nat) (ok : Positive (x :: xs)) :
    Positive (if x.lo+n < x.hi then ⟨x.lo+n,x.hi⟩ :: xs else xs) := by
  have tail : Positive xs := fun q m => ok q (.tail _ m)
  split
  · rename_i h
    simpa [Positive,h] using tail
  exact tail

theorem chunks (write : S → Chunk → Except E S) (missing : E)
    (step : ∀ s c t, inv s → 0 < c.units → write s c = .ok t → inv t)
    (fuel left : Nat) (xs ys : List Portion) (s last : S)
    (px : Positive xs) (py : Positive ys) (start : inv s) (run : postChunks write missing fuel left xs ys s = .ok last) : inv last := by
  induction fuel generalizing left xs ys s with
  | zero => cases run; exact start
  | succ fuel ih =>
    by_cases zero : left = 0
    · simp [postChunks,zero,pure,Except.pure] at run; exact run ▸ start
    simp [postChunks,zero,pure,Except.pure,bind,Except.bind] at run
    cases xs with
    | nil => contradiction
    | cons x xt =>
      cases ys with
      | nil => contradiction
      | cons y yt =>
        dsimp only at run
        split at run
        · contradiction
        rename_i next h
        let n := min left (min (x.hi-x.lo) (y.hi-y.lo))
        have pos : 0 < n := by
          have a := px x (.head _)
          have b := py y (.head _)
          dsimp only [n]
          omega
        exact ih _ _ _ next (rest x xt n px) (rest y yt n py)
          (step _ ⟨x.lo,y.lo,n⟩ _ start pos h) run

theorem packed (entries : S → List Match) (value : S → Nat)
    (write : (s : S) → (c : Chunk) → Except E {t : S //
      c.Records (entries s) (entries t) ∧ value t = value s + c.units})
    (missing : E) (limit : Option Nat) (xs ys : List Portion) (s : S)
    (step : ∀ a c t, inv a → 0 < c.units → write a c = .ok t → inv t.val)
    (px : Positive xs) (py : Positive ys) (last) (start : inv s)
    (run : packAvailable entries value write missing limit xs ys s = .ok last) : inv last.val := by
  simp only [packAvailable,pure,Except.pure] at run
  split at run
  · contradiction
  rename_i out h
  cases run
  unfold packJournal at h
  refine chunks inv _ _ ?_ _ _ _ _ _ _ px py start h
  intro a c t ok pos hit
  cases w : write a c with
  | error e => simp [w,Except.map] at hit
  | ok r =>
    simp [w,Except.map] at hit
    exact hit ▸ step a c r ok pos w

end Obligations.Audit.PackingInvariant
