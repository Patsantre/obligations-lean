import Audit.BookEffectivePatch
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

theorem baseCommon (w : Worlds) (h : (Here) w []) :
    common R F ((AtD) []) ((Read) w []) := by
  intro j _
  obtain ⟨x,_,v,e⟩ := oneSlot p out a b other cut day amount terms r s w [] h j
  refine ⟨x,v,?_⟩
  intro i eq _
  subst j
  exact e

theorem extend (fixed : staticRows s) (w : Worlds) (h : (Here) w [])
    (f : FilingBounds → Nat) (bounds : ∀ xs, (B) xs (f ((Sig) xs))) :
    (OK) (patch p out a b other cut day amount terms r s w f) := by
  intro u hu
  rw [show u = (At) u.history from hu]
  let xs := u.history
  have each (j : Slot R) : (One) (patch p out a b other cut day amount terms r s w f) xs j := by
    by_cases eq : j = U
    · subst j
      obtain ⟨x,_,_,old⟩ := oneSlot p out a b other cut day amount terms r s w [] h U
      refine ⟨_,suit_patch p out a b other cut day amount terms r s f w xs,(BookChronology.range ..).mpr (bounds xs),?_⟩
      rw [read_patch]
      rintro (k|k) y hit
      · cases k <;> first | (cases hit <;> rfl) | exact old (.inl .credit) _ hit
      cases hit
    obtain ⟨x,hx,v,e⟩ := oneSlot p out a b other cut day amount terms r s w [] h j
    have expl : explains R F ((AtD) []) ((Read) w []) j x := by
      refine ⟨v,?_⟩
      intro i he _
      subst j
      exact e
    have moved := move_explanation p out a b other cut day amount terms r s fixed _ (f ((Sig) xs)) [] xs j eq x expl
    refine ⟨x,(other_patch p out a b other cut day amount terms r s f w xs j eq).trans hx,moved.1,?_⟩
    rw [read_patch]
    obtain ⟨_,i,he⟩ := j
    subst_vars
    exact moved.2 i rfl (BookFill.active p out a b other cut day amount terms s i.1 _)
  intro i _
  exact each (index R i)

end Obligations.Audit.BookEffective
