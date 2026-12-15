import Audit.BookBandsMixed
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

set_option quotPrecheck false
local notation "records" => fun zs : List (Submission Id Party) => short (zs.bind brief)
local notation "fee" => fun f => (short (brief f)).2.2 + (short (brief f)).1

open Security Consistency Composition SuretyConsistency

def compatible (cap : Nat) (s : State) (p : Protected) :=
  decide (lo cap s ≤ min cap p.confirmed ∧ min cap (upper p) ≤ hi cap s)

def verify :=
  (selections xs).all fun ys => compatible amount ((records) ys) ((detail) ys)

def sound := ∀ n, min amount ((detail) xs).confirmed ≤ n →
    n ≤ min amount (upper ((detail) xs)) →
    Witness filingModel (docket out m day amount (xs.bind brief)) n

theorem endpoints : within amount ((records) xs) ((detail) xs) ↔
    sound t key tr part w day m xs u out amount brief := by
  constructor
  · intro h n l r
    exact (BookChronology.range _ _ _ _ _).mpr
      ⟨Nat.le_trans h.1 l,Nat.le_trans r h.2⟩
  intro h
  have valid : min amount ((detail) xs).confirmed ≤ min amount (upper ((detail) xs)) :=
    by unfold upper; omega
  exact ⟨((BookChronology.range _ _ _ _ _).mp (h _ (Nat.le_refl _) valid)).1,
    ((BookChronology.range _ _ _ _ _).mp (h _ valid (Nat.le_refl _))).2⟩

theorem verified : verify t key tr part w day m xs u out amount brief = true ↔
    ∀ ys : List (Submission Id Party), (∀ a ∈ ys, a ∈ xs) →
      sound t key tr part w day m ys u out amount brief := by
  simp only [verify,List.all_eq_true,compatible,decide_eq_true_eq,← endpoints]
  exact mixed _ _ _ _ _ _ _ _ _ _ _ _

theorem failure : verify t key tr part w day m xs u out amount brief = false ↔
    ∃ ys ∈ selections xs, ∃ n, min amount ((detail) ys).confirmed ≤ n ∧
      n ≤ min amount (upper ((detail) ys)) ∧
      ¬ Witness filingModel (docket out m day amount (ys.bind brief)) n := by
  rw [← Bool.not_eq_true]
  simp only [verify,List.all_eq_true,compatible,decide_eq_true_eq]
  change (¬ ∀ ys ∈ selections xs, within amount ((records) ys) ((detail) ys)) ↔ _
  simp only [endpoints,sound,Classical.not_forall,not_imp]
  constructor
  · rintro ⟨ys,e,n,a,b,h⟩; exact ⟨ys,e,n,a,b,h⟩
  rintro ⟨ys,e,n,a,b,h⟩; exact ⟨ys,e,n,a,b,h⟩

end Obligations.Audit.BookBands
