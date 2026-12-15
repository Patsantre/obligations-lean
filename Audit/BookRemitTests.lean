import Audit.BookRemitPool
namespace Obligations.Audit.BookRemit
open ClaimTransfer
variable {K P : Type}
open Bargain

theorem posted [DecidableEq K] [DecidableEq P] (t : Turnover) (r : CollectionRule)
    (deal right key : K) (a b : P) (l : AtOld) (cut : Surety.Moment) :
    t.addLot r deal right key a b l [] cut = .ok
      ⟨t.least+l.owed r 0,t.most+l.owed r l.possibleAssigned,t.handed+l.forwarded⟩ := by rfl

def half : CollectionRule := .fraction 1 2 (by decide) (by decide)
def item (n m f : Nat) : AtOld :=
  {credited := n,misdirected := m,handedFromMisdirected := f,possibleAssigned := m+f}

def trial (r : CollectionRule) (n m f : Nat) :=
  ({} : Turnover).addLot r 1 2 3 4 5 (item n m f) [] ⟨9,0⟩

theorem uncertain : trial half 4 8 2 = .ok ⟨0,5,2⟩ := by rfl
theorem fixed : trial half 4 0 5 = .ok ⟨0,0,5⟩ := by rfl
theorem two : Feasible half [item 4 8 2,item 4 8 2] 9 ∧
    ¬ Feasible half [item 4 8 2,item 4 8 2] 11 := by
  rw [exact,exact]
  decide

end Obligations.Audit.BookRemit
