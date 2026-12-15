import Audit.BookAccessoryTable
namespace Obligations.Audit.BookAccessory
open Security
variable {K P W : Type} [DecidableEq K] {n : Nat}

def repairCase : RepairNovation Nat String := ⟨0,1,"ремонт",100,60,3,true⟩

theorem refund_gap :
    (repairCase.accounts 4 (.ongoingWithLoss 25)).creditedToLoss = 25 ∧
    (repairCase.accounts 5 .accepted).refundable = 60 ∧
    close repairCase [25] = ⟨25,35,0⟩ ∧
    close repairCase [25,40] = ⟨60,0,5⟩ ∧
    close {repairCase with carryDeposit := false} [25] = ⟨0,60,25⟩ := by decide

def pair (i : Fin 2) : Instrument String :=
  ⟨base.id,if i = 0 then .surety else .pledge,true,none,false,true⟩

theorem overlap :
    (∀ i, capacity base (pair i) = 290) ∧
    ¬ fits base pair (fun _ => 290) ∧
    (∃ x, fits base pair x ∧ PluralObligation.sumMembers 2 x = 290) := by
  refine ⟨?_,fun h => (by decide : ¬ PluralObligation.sumMembers 2 (fun _ => 290) ≤ base.due) h.2,?_⟩
  · intro i
    unfold pair
    split <;> rfl
  exact (achievable ..).mpr (by decide)

theorem installment :
    let a : Installments Nat Nat :=
      ⟨0,1,2,1,100,[⟨2,40⟩,⟨3,60⟩],by decide,[⟨2,40⟩,⟨3,60⟩]⟩
    let i : Instrument Nat := ⟨0,.surety,true,none,false,true⟩
    (a.position 2).due = 0 ∧ i.backing (a.position 2) = .accessory .contract 60 ∧
    i.backing (a.position 3) = .absent ∧
    i.backing (loanPosition a (.invalid (.fixed ⟨1,1,by decide⟩)) {} 2) =
      .accessory .restitution 60 := by decide

theorem separate_terms :
    let p := {base with balance := 0, due := 0, withinBalance := Nat.le_refl _}
    (Instrument.mk p.id .independentGuarantee true none false true).backing p = .independentTerms ∧
    (Instrument.mk p.id .surety true none false true).backing p = .absent ∧
    (Instrument.mk p.id .pledge false none false true).backing base = .absent ∧
    base.claim id = some ⟨base.debtor,base.creditor,.perform 290⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem incompatible_limits : ¬ ∃ cap, sameLimit [⟨200,120⟩,⟨100,80⟩] cap := by
  rintro ⟨cap,h⟩
  have x := h ⟨200,120⟩ (by simp)
  have y := h ⟨100,80⟩ (by simp)
  simp [compatible] at x y
  omega

end Obligations.Audit.BookAccessory
