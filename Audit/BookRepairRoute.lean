import Audit.BookRepairAfter
namespace Obligations.Audit.BookRepair
open Damages
open BookRestored (ref date)
open Surety (Moment)

def aggregate (a b later returned : Nat) :=
  (Loss.mk (a+later) 0 (min (a+later) returned) (min (a-b) (a+later-returned))).net

def separate (a b later returned : Nat) :=
  (Loss.mk (a+later) 0 (min a returned) (min (a-b) (a-returned))).net

theorem pooled (a b later returned : Nat) (h : b ≤ a) :
    aggregate a b later returned = b+later-returned := by
  simp only [aggregate,Loss.net]; omega

theorem targeted (a b later returned : Nat) (h : b ≤ a) :
    separate a b later returned = (b-returned)+later := by
  simp only [separate,Loss.net]; omega

theorem gap (a b later returned : Nat) (h : b ≤ a) :
    separate a b later returned =
      aggregate a b later returned + min later (returned-b) := by
  rw [pooled _ _ _ _ h,targeted _ _ _ _ h]; omega

def resolve (a b later returned : Nat) (earlierOnly : Option Bool) : Option Nat :=
  let x := separate a b later returned
  let y := aggregate a b later returned
  match earlierOnly with
  | some true => some x
  | some false => some y
  | none => if x = y then some x else none

theorem missing (a b later returned : Nat) (h : b ≤ a) :
    resolve a b later returned none = none ↔ b < returned ∧ 0 < later := by
  simp [resolve,pooled _ _ _ _ h,targeted _ _ _ _ h]
  omega

theorem actual (n r : Nat) : run 100 80 n r false = .ok (separate 100 80 n r) := by
  change Except.ok ((0+100+n-(0+min 100 (0+r)+min n 0)+0) -
    (0+min 20 (100-min 100 (0+r))+0)) = (Except.ok _ : Except (Issue String) Nat)
  congr 1
  simp only [separate, Loss.net]
  omega

end Obligations.Audit.BookRepair
