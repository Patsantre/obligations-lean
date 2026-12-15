import Audit.BookEffectiveIntegration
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

theorem seed :
    (∃ w : Worlds, (Here) w []) ↔ ∃ o, common R F (assess B₀ r) o := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨_,baseCommon p out a b other cut day amount terms r s w h⟩
  rintro ⟨o,h⟩
  let pick := fun j => h j (every_slot p out a b other cut day amount terms r s [] j)
  let w : Worlds := fun k => IdentityCompact.combine R F o
    (fun j => some (pick j).choose) k.1
  refine ⟨w,?_⟩
  intro i on
  have ok := (pick (index R i)).choose_spec
  exact ⟨_,rfl,ok.1,ok.2 i rfl on⟩

theorem decide105 (ord : b ≤ a) (fixed : staticRows s) (qs : List (Hist × Nat))
    (facts : BookDerive.Facts p out a b other cut day amount terms r s)
    (valid : validAt R P B₀ r)
    (eqV : BookBasis.Equality V) (ks : List (Keys))
    (enough : BookBasis.detects ((BookBasis.table (BookDerive.rows p out a b other cut day amount terms r s facts)).bind id) ks) :
    ((Valid) ∧ ∃ w : Worlds, (OK) w ∧
      ∀ t ∈ qs, (Read) w t.1 (.inl .surviving) = some t.2) ↔
    Nonempty (Full V) ∧
      (@BookEliminate.inspect _ _ eqV.test ks (BookBasis.table
        (BookDerive.rows p out a b other cut day amount terms r s facts)) &&
       check (qs.map fun t => ((Sig) t.1,t.2))) = true := by
  rw [amounts105 p out a b other cut day amount terms r s ord fixed,seed,
    BookEliminate.local105 p out a b other cut day amount terms r s facts valid eqV ks enough,Bool.and_eq_true]
  exact ⟨fun h => ⟨h.2.1.1,h.2.1.2,h.2.2⟩,fun h => ⟨valid,⟨h.1,h.2.1⟩,h.2.2⟩⟩

end Obligations.Audit.BookEffective
