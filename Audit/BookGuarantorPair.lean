import Audit.BookGuarantorSettlement
namespace Obligations.Audit.BookGuarantor
open Surety
variable {K P : Type} [DecidableEq K] [DecidableEq P]

open PluralObligation RecourseAllocation RecourseAllocation.Reimbursement
open CoSuretyAllocation (Settlement)
variable {n face : Nat}


def payment (x y : Nat) (i j : Fin 2) : Nat :=
  if i = j then 0 else if i = 0 then x else y

def lePair (a : Shared 2 face) (x y first : Nat) :=
  reconcile a (payment x y)
    (fun i => if i = 0 then first else 0)
    (fun i => if i = 0 then first else a.outlay 0 + a.outlay 1)

theorem both (a : Shared 2 face) (x y first : Nat) :
    lePair a x y first ↔
      a.external.remaining = 0 ∧ first ≤ a.outlay 0 + a.outlay 1 ∧
      x ≤ a.outlay 0 - first ∧ y ≤ first - a.outlay 0 := by
  unfold lePair
  rw [reconciliation]
  have two (p : Fin 2 → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 := by
    refine ⟨fun h => ⟨h _,h _⟩,?_⟩
    rintro ⟨h,k⟩ i
    have vi := i.isLt
    have e : i = 0 ∨ i = 1 := by
      by_cases z : i.val = 0
      · exact Or.inl (Fin.ext z)
      exact Or.inr (Fin.ext (show i.val = 1 by omega))
    rcases e with rfl|rfl <;> assumption
  have pair (f : Fin 2 → Nat) : sumMembers 2 f = f 0 + f 1 := by
    change f 0 + (f 1 + 0) = _
    simp
  simp only [valid,two,pair,least,most,receivedBy,paidBy,payment]
  simp
  split <;> split <;> omega

end Obligations.Audit.BookGuarantor
