import Audit.BookBandsLinked
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
  (t : Terms Id Party) (key : Id) (tr : Nat) (part : Component)
  (w : Window) (day : Nat) (m : Moment) (xs : List (Submission Id Party))

variable (u : Band) (certain : Bool) (i : Nat)
local notation "U" => protectedUnit t key tr part w day (some m)
local notation "S" => supports t key tr part w day (some m)
variable (f : Submission Id Party)
local notation "collect" => fun ys => gather t key tr part w day (some m) ys (MProd.mk empty empty)
local notation "detail" => protection t key tr part u w day xs (some m)

local notation "portion" => share t key tr part w day m xs u

theorem cost_bound {α : Type} (ys : List α) (n : Nat) (test : α → Nat → Prop)
    (value : α → Nat) (enough : ∀ a ∈ ys, count (test a) n ≤ value a) :
    count (fun j => ∃ a ∈ ys, test a j) n ≤ cost value ys := by
  induction ys with
  | nil => simp [cost,empty_count]
  | cons a ys ih =>
    rw [cost]
    refine Nat.le_trans ?_ (Nat.add_le_add (enough a (by simp))
      (ih (fun g h => enough g (List.mem_cons_of_mem _ h))))
    apply union_bound
    rintro j ⟨g,mem,h⟩
    rcases List.mem_cons.mp mem with rfl|e
    · exact Or.inl h
    exact Or.inr ⟨g,e,h⟩

theorem maximum_bound (active : m.day ≤ day) (mem : f ∈ xs) :
    portion true f ≤ (detail).confirmed := by
  rw [confirmed_count,share_count _ _ _ _ _ _ _ _ _ _ _ active]
  exact mono_count _ fun j _ h =>
    (linked_union _ _ _ _ _ _ _ _ _ _ _ active).mpr ⟨f,mem,h⟩

theorem sum_bound (active : m.day ≤ day) :
    upper detail ≤ cost (portion false) xs := by
  rw [upper,upper_count]
  have e := congr_count u.past (fun j _ => linked_union t key tr part w day m xs u false j active)
  rw [e]
  apply cost_bound xs _ (fun g j => linkedUnit t key tr part w day m xs u false j g)
  intro g _
  rw [share_count _ _ _ _ _ _ _ _ _ _ _ active]
  exact Nat.le_refl _

open BookChronology
variable (out : PostedPayments Id Party) (amount : Nat)
  (brief : Submission Id Party → Lawsuits Id Party)
local notation "short" => summaryOf out m day

theorem containment (active : m.day ≤ day)
    (bottom : ∀ g ∈ xs, (short (brief g)).2.1 ≤ portion true g)
    (top : ∀ g ∈ xs, portion false g ≤ (short (brief g)).2.2 + (short (brief g)).1) :
    sound t key tr part w day m xs u out amount brief := by
  apply (endpoints ..).mp
  have lower := (floor_le day m xs out brief (detail).confirmed).mpr
    (fun g mem => Nat.le_trans (bottom g mem) (maximum_bound _ _ _ _ _ _ _ _ _ g active mem))
  have more := sum_bound t key tr part w day m xs u active
  have le {α : Type} (ys : List α) (v r : α → Nat) (ok : ∀ g ∈ ys, v g ≤ r g) :
      cost v ys ≤ cost r ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons g ys ih =>
      exact Nat.add_le_add (ok g (by simp)) (ih fun b hb => ok b (List.mem_cons_of_mem _ hb))
  have total := Nat.le_trans more (le xs _ _ top)
  unfold within lo
  rw [price]
  simp only at lower total ⊢
  omega

end Obligations.Audit.BookBands
