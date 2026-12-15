import Audit.BookRanksThird
namespace Obligations.Audit.BookRanks
open Consistency Composition

open BookCoercion PersonalLiquidationConsistency

def old : Row := ⟨11,6,5,3,by decide,by decide,by decide⟩
def second (n : Nat) : Row := ⟨n,n,n,0,Nat.le_refl _,Nat.le_refl _,Nat.zero_le _⟩

theorem overcommitted :
    (∃ p, matchesRows 8 [old] p) ∧ (∃ p, matchesRows 8 [second 4] p) ∧
      ¬ ∃ p, matchesRows 8 [old,second 4] p := by
  simp only [possible_exact]
  decide

def additional (n : Nat) : Entry String Nat String := ⟨2,"Д","RUB","другой банк",second n⟩

theorem third_case (n : Nat) (k : Bool) :
    withBanks .author true false true false .deathFirst 17 [additional n] k false ↔ n ≤ 3 := by
  rw [named105]
  simp [scopeExtra,distinct,additional,total,second,show "другой банк" ≠ "Д" by decide,
    show "другой банк" ≠ "старший" by decide]

theorem duplicate (k : Bool) :
    ¬ withBanks .author true false true false .deathFirst 17 [additional 1,additional 1] k false := by
  rw [named105]
  simp [scopeExtra,distinct,additional]

def conflict : Sources (fun _ : Unit => Nat)
  | _, .terms => some 1
  | _, .statute => some 2
  | _, _ => none

theorem no_tender : ¬ ∃ t, (rules conflict).Proper t := by
  rw [feasible conflict (fun _ => 0)]
  exact fun no => no ⟨(),.terms,.statute,1,2,⟨rfl,.inl rfl⟩,⟨rfl,.inl rfl⟩,by decide⟩

def mixed : Sources (fun _ : Bool => Nat)
  | false, .otherAct => some 1
  | false, .usual => some 2
  | true, .custom => some 3
  | _, _ => none

theorem issue_specific :
    (rules mixed).Proper (fun i => if i then 3 else 1) := by
  rw [proper_exact]
  rintro i src v ⟨e,h⟩
  cases i <;> cases src <;> simp [mixed] at e <;> subst v <;> try rfl
  have no := h.resolve_left (by decide)
  cases no .otherAct rfl

end Obligations.Audit.BookRanks
