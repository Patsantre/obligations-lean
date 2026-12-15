import Audit.BookSpectrumScope
namespace Obligations.Audit.BookSpectrum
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

theorem preserve105 (ks : List (Pairs)) :
    ∃ xs : List (Subtype (Scope)), ∀ o : Worlds,
      ((Valid) ∧ attainable R P (Mark) r (Scope) ks o) ↔
        (∀ b ∈ xs, validAt R P b.val r) ∧ partialArchive R P (Mark) r (Scope) ks xs o :=
  without_prior_solution R P (Mark) r (Scope) ks

theorem joint105 :
    ∃ xs : List (Subtype (Scope)), (Archive) ↔
      (∀ b ∈ xs, validAt R P b.val r) ∧
      ∃ w : Worlds, ∀ b ∈ xs, ∀ i, answers R P (Mark) r b.val i w :=
  finite_decision R P (Mark) r (Scope)

theorem screened105 :
    ∃ xs : List (Subtype (Scope)),
      BookEliminate.screened R P (Mark) r (Scope) ↔
      (∀ b ∈ xs, validAt R P b.val r) ∧
      ∃ w : Worlds, ∀ b ∈ xs, ∀ i, answers R P (Mark) r b.val i w := by
  obtain ⟨xs,a₀⟩ := joint105 p out a b other cut day amount terms r s
  exact ⟨xs,(BookEliminate.screen_exact ..).trans a₀⟩

end Obligations.Audit.BookSpectrum
