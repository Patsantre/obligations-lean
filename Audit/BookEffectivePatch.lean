import Audit.BookSpectrumAll
namespace Obligations.Audit.BookEffective
open BookFill BookCoupled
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
local notation "W" => BookSuretyPayment.whole p out a b other cut day amount D
local notation "F" => BookColumns.book R W
local notation "U" => index R (paragraph Tag.suit,())
local notation "AtD" => fun xs => assess (stamp cut day xs) r
set_option maxHeartbeats 3000000
local notation "G" => works R (BookColumns.plan R W) (BookChronology.histories cut day) r
local notation "B" => fun xs n => lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)
set_option maxRecDepth 8192
local notation "P" => BookColumns.plan R W
local notation "B₀" => stamp cut day ([] : Lawsuits Id Party)


open ParagraphFields BookCoherence
local notation "Keys" => BookSuretyPayment.Key ⊕ X
local notation "Mark" => BookBasis.docketMark (X := X) out cut day amount
local notation "Hist" => Lawsuits Id Party
local notation "At" => stamp cut day
local notation "Sig" => fun xs : Hist => Assessment.history (docket out cut day amount xs)
local notation "Inputs" => fun j xs => inputs R F ((AtD) xs) j

local notation "Rule" => BookCoupled.permits p out a b other cut day amount terms s
set_option quotPrecheck false
local notation "Valid" => (∀ u, BookChronology.histories cut day u → validAt R P u r)
local notation "Archive" => BookBasis.archive p out a b other cut day amount terms r s
local notation "Worlds" => World R P (Option SuretyConsistency.FilingBounds)

local notation "Read" => BookCoupled.read p out a b other cut day amount terms r s
local notation "Scope" => @BookChronology.histories Id Party cut day
local notation "Sheet" => fun w xs => atHistory R P (Mark) r ((At) xs) w
local notation "OK" => fun w => ∀ u, (Scope) u → ∀ i, answers R P (Mark) r u i w
local notation "Pairs" => (Keys) × Option SuretyConsistency.FilingBounds

open SuretyConsistency (FilingBounds)
local notation "Here" => fun w xs => ∀ i, answers R P (Mark) r ((At) xs) i w
local notation "One" => fun w xs j => ∃ x, (Sheet) w xs (.inr j) = some x ∧
  Witness (localAt R F j).model ((Inputs) j xs) x ∧
  extendsReport ((Read) w xs) (((W).source j).report x)

theorem oneSlot (w : Worlds) (xs : Hist) (h : (Here) w xs) (j : Slot R) :
    (One) w xs j := by
  obtain ⟨_,i,e⟩ := j
  subst_vars
  exact h i (BookFill.active p out a b other cut day amount terms s i.1 _)

noncomputable def patch (w : Worlds) (f : FilingBounds → Nat) : Worlds := by
  letI := Classical.typeDecidableEq (Slot R)
  rintro ⟨k,t⟩
  cases k with
  | inl k =>
    exact setSurviving ((Read) w []) (((show Option FilingBounds from t).map f).getD 0) k
  | inr j =>
    by_cases e : j = U
    · subst j
      exact some (f (show Assessment FilingBounds Unit from t).history)
    exact (Sheet) w [] (.inr j)

variable (f : FilingBounds → Nat)
local notation "New" => patch p out a b other cut day amount terms r s
theorem read_patch (w : Worlds) (xs : Hist) :
    (Read) ((New) w f) xs = setSurviving ((Read) w []) (f ((Sig) xs)) := by
  funext k
  cases k with
  | inr => rfl
  | inl k => cases k <;> rfl

theorem suit_patch (w : Worlds) (xs : Hist) :
    (Sheet) ((New) w f) xs (.inr U) = some (show Answer R F U from f ((Sig) xs)) := by
  simp only [atHistory,patch,dif_pos rfl,dif_pos trivial]
  rfl

theorem other_patch (w : Worlds) (xs : Hist) (j : Slot R) (off : j ≠ U) :
    (Sheet) ((New) w f) xs (.inr j) = (Sheet) w [] (.inr j) := by
  simp only [atHistory,patch,dif_neg off]

end Obligations.Audit.BookEffective
