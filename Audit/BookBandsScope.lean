import Audit.BookBandsWitness
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
  (t : Terms Id Party) (key : Id) (tr : Nat) (part : Component)
  (w : Window) (day : Nat) (cut : Option Moment) (xs : List (Submission Id Party))

variable (u : Band) (certain : Bool) (i : Nat)
local notation "R" => gather t key tr part w day cut xs (MProd.mk empty empty)
local notation "P" => protection t key tr part u w day xs cut

def protectedUnit :=
  inside u i ∧
  (day ≤ w.last ∨ present t key tr part w day cut xs true certain i) ∧
  (cut.any (fun m => decide (m.day ≤ day)) ≠ true ∨
    present t key tr part w day cut xs false certain i)

theorem collected (term : Bool) :
    seen term certain i R ↔ present t key tr part w day cut xs term certain i := by
  rw [gather_exact]
  have no : ¬seen term certain i ⟨empty,empty⟩ := by
    cases term <;> cases certain <;> change ¬hit [] i <;> simp [hit]
  simp [no]

theorem complete_hit : hit (bands certain (complete u)) i ↔ inside u i := by
  cases certain <;> change hit [u] i ↔ _ <;> simp [hit]

theorem unit_exact :
    inside u i ∧ hit (unionAt w day cut u R certain) i ↔
      protectedUnit t key tr part w day cut xs u certain i := by
  rw [unionAt,hit_intersections,protectedUnit]
  have a : hit (bands certain (R).snd) i ↔ present t key tr part w day cut xs true certain i :=
    collected t key tr part w day cut xs certain i true
  have b : hit (bands certain (R).fst) i ↔ present t key tr part w day cut xs false certain i :=
    collected t key tr part w day cut xs certain i false
  by_cases hu : inside u i
  · unfold limit scope
    split <;> split <;> simp_all only [a,b,complete_hit,hu,not_true_eq_false,true_and,
      true_or,false_or,ne_eq,not_false_eq_true]
  simp [hu]

theorem eligible (h : protectedUnit t key tr part w day cut xs u true i) :
    protectedUnit t key tr part w day cut xs u false i := by
  have lift (term) : present t key tr part w day cut xs term true i →
      present t key tr part w day cut xs term false i := by
    rintro ⟨x,m,a,b,c⟩
    exact ⟨x,m,a,b,Or.inl (c.elim id fun z => by cases z.1)⟩
  exact ⟨h.1,h.2.1.imp id (lift true),h.2.2.imp id (lift false)⟩

theorem measure :
    coveredUnits u (unionAt w day cut u R certain) =
      count (protectedUnit t key tr part w day cut xs u certain) u.past := by
  rw [covered_exact]
  exact congr_count _ (fun j _ => unit_exact t key tr part w day cut xs u certain j)

end Obligations.Audit.BookBands
