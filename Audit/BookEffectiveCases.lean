import Audit.BookEffectivePairs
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

open BookFill.Identity BookFill.ChargeTests
def requests {r : Profile} (d : Case Id Party r) := realizes d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows

theorem casePairs {r : Profile} (d : Case Id Party r) (q : Hist → Nat → Prop) :
    requests d q ↔ ∀ xs n ys m, q xs n → q ys m → requests d (two xs n ys m) := by
  have base := (BookBasis.oneFile d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows d.debt d.undertaking d.before
    d.after d.ord d.now d.fixed []).mpr ((BookBasis.anchor105 d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows d.ord d.fixed []).mp d.good)
  exact (pairwise105 d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows d.fixed q).trans
    ⟨And.right,fun h => ⟨base,h⟩⟩

theorem sarbashBoth (n : Int) (hn : 0 ≤ n ∧ n ≤ 30)
    (q : Lawsuits String String → Nat → Prop) (date : Bool) :
    requests (instanceAtDate n hn date) q ↔
      ∀ xs a ys b, q xs a → q ys b → requests (instanceAtDate n hn date) (two xs a ys b) :=
  casePairs _ q

end Obligations.Audit.BookEffective
