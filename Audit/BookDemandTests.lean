import Audit.BookDemandTable
namespace Obligations.Audit.BookDemand
open PluralObligation
open BookRemedies (Reorder)
open Account (ExternalEvent)
variable {n face : Nat}

def million : Ledger 3 1000000 := Account.start .solidaryDebtors

theorem freedom (i : Fin 3) (others : List (Fin 3)) :
    valid million (sendTo (i :: others) 1000000) :=
  (any_group _ _ _ _).mpr ⟨by decide,by decide⟩

theorem shares_example :
    valid million [ .demand 0 100000, .demand 1 200000, .demand 2 700000 ] := by
  simp [valid,stepOK,Account.afterEvent,Account.claimAmount]
  decide

def partialHistory : List (ExternalEvent 3) :=
  [.demand 1 1000000,.demand 0 1000000,.satisfied 0 400000]

theorem still_bound (i : Fin 3) (others : List (Fin 3)) (k : Nat) :
    valid million (partialHistory ++ sendTo (i :: others) k) ↔ 0 < k ∧ k ≤ 600000 := by
  rw [after_group]
  have ok : valid million partialHistory := by
    simp [partialHistory,valid,stepOK,Account.afterEvent]
    decide
  rw [and_iff_right ok]
  rfl

theorem order_matters (i j : Fin 3) :
    valid million [.demand i 1000000,.satisfied j 400000] ∧
    ¬ valid million [.satisfied j 400000,.demand i 1000000] := by
  simp only [exact_threshold,positive,need]
  decide

theorem award (i j : Fin 3) (k : Nat) :
    valid million [.judgment i k,.demand j 1000000] := by
  simp only [exact_threshold,positive,need]
  decide

theorem excess (i j : Fin 3) :
    ¬ valid million [.satisfied i 400000,.satisfied j 700000] ∧
    (replay million [.satisfied i 400000,.satisfied j 700000]).remaining = 0 := by
  simp only [exact_threshold,positive,need,balance,cash]
  decide

end Obligations.Audit.BookDemand
