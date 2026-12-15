import Audit.BookFillGuaranteeTests
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open BookChronology hiding Field
open BookSuretyPayment
open BookBankGap (Field)
variable {Id Party X : Type} {V : X → Type}
variable (terms : Terms) (xs : Lawsuits Id Party) (r : Profile)
open Surety (Moment)
variable {K : Type} [DecidableEq K]
variable {J : Type} [DecidableEq J] (a : Block K) (b : Block J)

structure Split where
  apart : ∀ i j, a.root i ≠ b.root j

variable (sep : Split a b)
def combinedRoot : K ⊕ J → Paragraph
  | .inl i => a.root i
  | .inr j => b.root j

def combine (distinct : Split a b) : Block (K ⊕ J) where
  root := combinedRoot a b
  distinct := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (a.distinct i j e)
    · exact False.elim (distinct.apart i j e)
    · exact False.elim (distinct.apart j i e.symm)
    exact congrArg Sum.inr (b.distinct i j e)
  need := by rintro (i|j); exact a.need i; exact b.need j
  primary := by rintro (i|j); exact a.primary i; exact b.primary j
  unrestricted := by rintro (i|j); exact a.unrestricted i; exact b.unrestricted j
  args
    | .inl i => a.args i
    | .inr j => b.args j

variable (u : a.Source) (v : b.Source)
def combineSource (sep : Split a b) (u : a.Source) (v : b.Source) : (combine a b sep).Source where
  cut | .inl i => u.cut i | .inr j => v.cut j
  known | .inl i => u.known i | .inr j => v.known j
  facts
    | .inl i => u.facts i
    | .inr j => v.facts j

def combineValues (sep : Split a b) (x : a.values) (y : b.values) : (combine a b sep).values
  | .inl i => x i
  | .inr j => y j

theorem combined_valid :
    (combine a b sep).valid terms r (combineSource a b sep u v) ↔
      a.valid terms r u ∧ b.valid terms r v := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i),fun j => h (.inr j)⟩
  rintro ⟨l,h⟩ (i|j)
  · exact l i
  exact h j

theorem combined_solved (x : a.values) (y : b.values) :
    (combine a b sep).solved terms r (combineSource a b sep u v) (combineValues a b sep x y) ↔
      a.solved terms r u x ∧ b.solved terms r v y := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i),fun j => h (.inr j)⟩
  rintro ⟨l,h⟩ (i|j)
  · exact l i
  exact h j

end Obligations.Audit.BookFill
