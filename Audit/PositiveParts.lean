import Audit.OpenPartsConsistency
import Audit.MoveDates

namespace Obligations.Audit.PositiveParts
open Delay
open Subsidiary (Portion)
open Surety (Moment)

def Positive (xs : List Portion) := ∀ p ∈ xs, p.lo < p.hi

theorem insert (p : Portion) (xs : List Portion) (ok : Positive xs) (pos : p.lo < p.hi) :
    Positive (orderedInsert (fun x y => x.lo < y.lo) p xs) := by
  induction xs with
  | nil => simpa [Positive,orderedInsert] using pos
  | cons q qs ih =>
    have h := ok q (.head _)
    have tail : Positive qs := fun x m => ok x (.tail _ m)
    unfold orderedInsert
    split
    · simpa [Positive,pos,h] using tail
    · simpa [Positive,h] using ih tail

theorem merge (xs acc : List Portion) (ok : Positive xs) (start : Positive acc) :
    Positive (mergeAdjacent xs acc) := by
  induction xs generalizing acc with
  | nil => exact fun p m => start p (MoveDates.reverseMember m)
  | cons q qs ih =>
    have h := ok q (.head _)
    have tail : Positive qs := fun x m => ok x (.tail _ m)
    cases acc with
    | nil => exact ih _ tail (by simpa [Positive] using h)
    | cons a rest =>
      rw [mergeAdjacent]
      apply ih _ tail
      split
      · rename_i eq
        have ha := start a (.head _)
        have both : a.lo < q.hi := by simp at eq; omega
        have good : Positive rest := fun x m => start x (.tail _ m)
        simpa [Positive,both] using good
      simpa [Positive,h] using start

theorem live (read : Portion → Except E Nat) (xs acc out : List Portion)
    (bound : ∀ q n, read q = .ok n → n ≤ q.hi-q.lo) (start : Positive acc)
    (run : liveSuffixes read xs acc = .ok out) : Positive out := by
  induction xs generalizing acc with
  | nil => cases run; exact start
  | cons q qs ih =>
    cases h : read q with
    | error err => simp [liveSuffixes,h,bind,Except.bind] at run
    | ok n =>
      by_cases pos : 0 < n
      · simp [liveSuffixes,h,pos,bind,Except.bind] at run
        have cap := bound q n h
        exact ih _ (insert ⟨q.hi-n,q.hi⟩ _ start (show q.hi-n < q.hi by omega)) run
      simp [liveSuffixes,h,pos,bind,Except.bind] at run
      exact ih _ start run

theorem opened [DecidableEq P] (c : Case String P) (p : Portion) (cut seen : Moment)
    (out : List Portion) (run : c.openParts p cut seen = .ok out) : Positive out := by
  let read := fun q => (c.position q cut seen).map Position.outstanding
  have bound (q : Portion) (n : Nat) (ok : read q = .ok n) : n ≤ q.hi-q.lo := by
    cases checked : c.position q cut seen with
    | error err => simp [read,checked,Except.map] at ok
    | ok v =>
      simp [read,checked,Except.map] at ok
      exact ok ▸ OpenPartsConsistency.position_bound _ _ _ _ _ _ _ checked
  simp only [Case.openParts,bind,Except.bind,pure,Except.pure] at run
  split at run
  · contradiction
  split at run
  · contradiction
  rename_i xs h
  cases run
  exact merge xs [] (live read _ [] xs bound (by simp [Positive]) h) (by simp [Positive])

end Obligations.Audit.PositiveParts
