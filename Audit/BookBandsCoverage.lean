import Audit.BookBandsEnvelope
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
  (t : Terms Id Party) (key : Id) (tr : Nat) (part : Component)
  (w : Window) (day : Nat) (m : Moment) (xs : List (Submission Id Party))

variable (u : Band)
open BookChronology
variable (out : PostedPayments Id Party) (amount : Nat)
  (brief : Submission Id Party → Lawsuits Id Party)
local notation "detail" => fun zs => protection t key tr part u w day zs (some m)
local notation "short" => summaryOf out m day

open Security Consistency Composition SuretyConsistency

theorem criterion (active : m.day ≤ day) (simple : ∀ f ∈ xs, direct f) :
    (∀ f ∈ xs, within amount (short (brief f)) ((detail) [f])) ↔
    ∀ ys : List (Submission Id Party), (∀ f ∈ ys, f ∈ xs) →
      ∀ n, min amount ((detail) ys).confirmed ≤ n → n ≤ min amount (upper ((detail) ys)) →
        Witness filingModel (docket out m day amount (ys.bind brief)) n := by
  constructor
  · intro h ys sub n l r
    have bounds := all_lists t key tr part w day m ys u out amount brief active
      (fun f mem => simple f (sub f mem)) (fun f mem => h f (sub f mem))
    exact (BookChronology.range _ _ _ _ _).mpr
      ⟨Nat.le_trans bounds.1 l,Nat.le_trans r bounds.2⟩
  intro h f mem
  have one := h [f] (by simpa using mem)
  have valid : min amount ((detail) [f]).confirmed ≤ min amount (upper ((detail) [f])) :=
    by unfold upper; omega
  have l := (BookChronology.range _ _ _ _ _).mp (one _ (Nat.le_refl _) valid)
  have r := (BookChronology.range _ _ _ _ _).mp (one _ valid (Nat.le_refl _))
  have eq : [f].bind brief = brief f := List.append_nil _
  rw [eq] at l r
  exact ⟨l.1,r.2⟩

end Obligations.Audit.BookBands
