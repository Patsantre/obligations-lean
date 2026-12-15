import Audit.BookBandsSubsets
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

theorem price : hi amount ((records) xs) = min amount (cost (fee) xs) := by
  have eq : ((records) xs).2.2 + ((records) xs).1 = cost (fee) xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change (short (brief x ++ xs.bind brief)).2.2 + (short (brief x ++ xs.bind brief)).1 = _
      rw [summary_join,cost]
      simp only [merge] at *
      omega
  exact congrArg (min amount) eq

theorem floor_le (n : Nat) :
    ((records) xs).2.1 ≤ n ↔ ∀ a ∈ xs, (short (brief a)).2.1 ≤ n := by
  induction xs with
  | nil => exact ⟨by simp,fun _ => Nat.zero_le _⟩
  | cons x xs ih =>
    change (short (brief x ++ xs.bind brief)).2.1 ≤ n ↔ _
    rw [summary_join]
    simp only [merge,List.mem_cons]
    simp only at ih
    constructor
    · intro h a mem
      rcases mem with rfl|e
      · omega
      exact (ih.mp (by omega)) a e
    intro h
    have v := h x (Or.inl rfl)
    have g := ih.mpr fun a e => h a (Or.inr e)
    omega

theorem mixed :
    (∀ zs ∈ selections xs, within amount ((records) zs) ((detail) zs)) ↔
    ∀ ys : List (Submission Id Party), (∀ a ∈ ys, a ∈ xs) →
      within amount ((records) ys) ((detail) ys) := by
  refine ⟨?_,fun h zs z => h zs (selected z)⟩
  intro check ys sub
  obtain ⟨zs,mem,eq,le⟩ := finite_support (fee) xs ys sub
  have h := check zs mem
  have l := (inclusion t key tr part w day (some m) zs u ys (fun a => (eq a).mp)).1
  have r := (inclusion t key tr part w day (some m) ys u zs (fun a => (eq a).mpr)).2
  have low : ((records) ys).2.1 ≤ ((records) zs).2.1 := by
    apply (floor_le day m ys out brief _).mpr
    exact fun a e => (floor_le day m zs out brief _).mp (Nat.le_refl _) a ((eq a).mpr e)
  unfold within at h ⊢
  rw [price] at h ⊢
  simp only [lo,upper] at h low ⊢
  omega

end Obligations.Audit.BookBands
