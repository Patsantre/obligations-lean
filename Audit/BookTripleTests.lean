import Audit.BookTripleOrder
namespace Obligations.Audit.BookTriple
open CourtInterestSettlement

theorem unique (a b : AmountsDue) (i : a.interest = b.interest)
    (p : a.penalty = b.penalty) (v : a.total = b.total) : a = b := by
  have x : a.damages = b.damages := by unfold AmountsDue.total at v; omega
  cases a; cases b; simp_all

theorem merge (d p q : AmountsDue) :
    allocate (allocate d p) q = allocate d (add p q) := by
  apply unique _ _ (first ..) (second ..)
  rw [conservation,conservation,conservation,sum]
  omega

def paid : List AmountsDue → AmountsDue
  | [] => ⟨0,0,0⟩
  | p::xs => add p (paid xs)

theorem journal (d : AmountsDue) (xs : List AmountsDue) :
    xs.foldl allocate d = allocate d (paid xs) := by
  induction xs generalizing d with
  | nil => simp [allocate,paid]
  | cons p xs ih => rw [List.foldl_cons,ih,paid,merge]

theorem reorder (d : AmountsDue) (xs ys : List AmountsDue) (h : paid xs = paid ys) :
    xs.foldl allocate d = ys.foldl allocate d := by rw [journal,journal,h]

theorem different :
    (⟨1,0,0⟩ : AmountsDue).total = (⟨0,1,0⟩ : AmountsDue).total ∧
    allocate ⟨1,1,1⟩ ⟨1,0,0⟩ ≠ allocate ⟨1,1,1⟩ ⟨0,1,0⟩ := by decide

end Obligations.Audit.BookTriple
