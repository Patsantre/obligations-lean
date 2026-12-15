import Audit.BookMatrixModel
import Audit.BookMatrixTable
namespace Obligations.Audit.BookMatrix
open PluralObligation
variable {n m : Nat}

def sellers : Parties String 2 :=
  ⟨by decide,fun i => if i = 0 then "сын" else "отец",
    by intro i j h; by_cases a : i = 0 <;> by_cases b : j = 0 <;> simp [a,b] at h <;> first | omega | exact absurd h (by decide),
    "фермер",by intro i; dsimp; split <;> decide⟩

def tractor (unit : Nat) (auth : ProperRecipient.Authority) :=
  ledger sellers (.equal 2 unit) [⟨0,"сын",.unauthorized,unit⟩,⟨1,"сын",auth,unit⟩]

theorem price (unit : Nat) :
    (tractor unit .unauthorized).claimAmount 0 = 0 ∧
    (tractor unit .unauthorized).claimAmount 1 = unit ∧
    (tractor unit .authorized).claimAmount 1 = 0 ∧
    (tractor unit .unauthorized).remaining = unit := by
  have formula (a : ProperRecipient.Authority) := each sellers (.equal 2 unit)
    [⟨0,"сын",.unauthorized,unit⟩,⟨1,"сын",a,unit⟩]
  have s := (formula .unauthorized).2 0
  have f := (formula .unauthorized).2 1
  have v := (formula .authorized).2 1
  change _ = unit - (unit + 0) at s v
  change _ = unit - 0 at f
  simp only [Nat.add_zero,Nat.sub_self,Nat.sub_zero] at s f v
  refine ⟨s,f,v,?_⟩
  unfold tractor
  rw [← (formula .unauthorized).1]
  change _ + ((ledger sellers (.equal 2 unit) _).claimAmount 1 + 0) = unit
  rw [s,f]; omega

theorem rent (unit : Nat) (paid : Nat) :
    let a := Account.start (.severalDebtors (.equal 2 unit))
    a.claimAmount 0 = unit ∧ (a.post 0 paid).claimAmount 1 = unit ∧
    (a.post 0 paid).remaining = 2*unit - min paid unit :=
  ⟨rfl,(debtor (.equal 2 unit) 0 1 paid).1,(debtor (.equal 2 unit) 0 1 paid).2⟩

theorem all_pairs (unit k : Nat) :
    (∃ x : Matrix 2 2, realizes (fun _ => unit) (fun _ => unit) x ∧ x 0 0 = k) ↔ k ≤ unit := by
  rw [cell_iff _ _ _ _ rfl]
  simp only [allowed,sumConstant]
  omega

theorem infeasible :
    ¬ ∃ x : Matrix 2 2, fits (fun _ => 25) (fun _ => 25)
      (fun i j => if j = 0 then (if i = 0 then 20 else 6) else 0) x := by
  rintro ⟨x,h⟩
  have bad := ((remainder ..).mp h).1.2 0
  exact (by decide : ¬ (26 ≤ 25)) bad

end Obligations.Audit.BookMatrix
