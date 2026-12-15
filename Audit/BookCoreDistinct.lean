import Audit.BookCoreArchive
namespace Obligations.Audit.BookCore
open BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
  (terms : Terms) (r : Profile) (s : Supply Id Party V missing)
local notation "D" => rest terms s
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D
local notation "F" => BookColumns.book R W
local notation "U" => index R (paragraph Tag.suit,())
local notation "AtD" => fun xs => assess (stamp cut day xs) r
set_option maxHeartbeats 380000
local notation "G" => works R (BookColumns.plan R W) (histories cut day) r
local notation "B" => fun xs n => lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)
set_option maxRecDepth 8192
local notation "P" => BookColumns.plan R W
local notation "B₀" => stamp cut day ([] : Lawsuits Id Party)

open ParagraphFields
local notation "Keys" => BookSuretyPayment.Key ⊕ X
local notation "Rows" => Paragraph → List (Report (BookSuretyPayment.Key ⊕ X) (Value V))

open BookBasis
open BookEnumerate
set_option maxHeartbeats 1800000
open BookDerive

local notation "Ok" => consistent p out a b other cut day amount terms r s
local notation "Ix" => fun q => index R (q,())
theorem distinct (ys : List Paragraph) (bad : irreducible (Ok) ys)
    (q j : Paragraph) (mq : q ∈ ys) (mj : j ∈ ys) (ne : j ≠ q) : leader q ≠ leader j := by
  intro same
  have slot : (Ix) q = (Ix) j := by
    dsimp only
    rw [root_slot p cut day terms s q,same,← root_slot p cut day terms s j]
  obtain ⟨o,h⟩ := bad.2 q mq
  apply bad.1
  refine ⟨o,?_⟩
  intro x m
  by_cases e : x = q
  · subst x
    obtain ⟨f,t,g⟩ := h j ((kept _ _ _).mpr ⟨mj,ne⟩)
    refine ⟨f,?_,g⟩
    let emits := fun (i : Slot R) => ∃ x, Witness (localAt R F i).model
      (inputs R F ((AtD) []) i) x ∧ ((W).source i).report x = f
    change emits ((Ix) q)
    rw [slot]
    exact t
  · exact h x ((kept _ _ _).mpr ⟨m,e⟩)

theorem plural (valid : validAt R P B₀ r) (full : Nonempty (Full V))
    (ys : List Paragraph) (bad : irreducible (Ok) ys) :
    ∃ q ∈ ys, ∃ j ∈ ys, leader q ≠ leader j := by
  obtain ⟨o⟩ := full
  cases ys with
  | nil => exact (bad.1 ⟨o,by simp⟩).elim
  | cons q qs =>
    refine ⟨q,.head _,?_⟩
    apply Classical.byContradiction
    intro no
    have one : ∀ j ∈ q::qs, j = q := by
      intro j m
      exact Classical.byContradiction fun ne =>
        no ⟨j,m,distinct p out a b other cut day amount terms r s _ bad q j (.head _) m ne⟩
    have v := valid (q,()) (BookFill.active p out a b other cut day amount terms s q B₀)
    let i := (Ix) q
    obtain ⟨x,w⟩ := (instanceAt (number R i) ((F).args i)).registered.realizable (entry (number R i)).proved (inputs R F ((AtD) []) i) v.1
    let f := (F).write (q,()) x
    apply bad.1
    refine ⟨fun k => (f k).getD (o k),?_⟩
    intro j m
    have e := one j m
    subst j
    refine ⟨f,⟨x,w,rfl⟩,?_⟩
    intro k z hit
    change (f k).getD (o k) = z
    rw [hit]
    rfl

end Obligations.Audit.BookCore
