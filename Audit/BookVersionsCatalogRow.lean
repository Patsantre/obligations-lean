import Audit.BookVersionsCatalogExact
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment
namespace Catalog
variable {D : Type _} (src : D → Source P r) (lock : D → Prop)

deriving instance DecidableEq for Penalty.Findings
deriving instance DecidableEq for PenaltyConsistency.CourtHistory
deriving instance DecidableEq for GuaranteeLossConsistency.History

structure Stamp (H R : Type) where
  history : H
  cut : Surety.Moment
  known : Surety.Moment
  reading : R
  deriving DecidableEq

def stampOf {H R : Type} (a : Assessment H R) : Stamp H R :=
  ⟨a.history,a.cut,a.knownThrough,a.reading⟩

theorem stamp_eq {H R : Type} (a b : Assessment H R) : stampOf a = stampOf b ↔ a = b := by
  cases a
  cases b
  simp [stampOf]

structure Row where
  hearing : Stamp PenaltyConsistency.CourtHistory Penalty.MinimumUnitReading
  award : Option (Option Nat)
  loss : Stamp GuaranteeLossConsistency.History Unit
  amount : Option Int
  deriving DecidableEq

def row (s : Source P r) (held : Bool) : Row :=
  ⟨stampOf (BookSanctions.hearing s.court).assessment,
    if held || s.court.terms.record.isSome then some s.penalty else none,
    stampOf (BookBankGap.losses (bankData s.bank)),
    s.difference.map (fun d => d + (fee s : Int))⟩

variable (s t : Source P r) (a b : Bool)

theorem hearing_eq (hs : anchored s) (ht : anchored t) :
    (row s a).hearing = (row t b).hearing ↔ courtFacts s = courtFacts t := by
  rw [row,row,hs,ht]
  simp only [stamp_eq]
  constructor
  · intro eq
    rw [eq]
  intro eq
  injection eq

theorem loss_eq : (row s a).loss = (row t b).loss ↔ lossKey s = lossKey t := by
  rw [lossKey,lossKey,s.describes.source,t.describes.source]
  simp only [row,stamp_eq]
  constructor
  · intro eq
    rw [eq]
  intro eq
  injection eq

theorem award_eq (x : Option Nat) :
    (row s a).award = some x ↔
      (a = true ∨ s.court.terms.record ≠ none) ∧ s.penalty = x := by
  cases e : s.court.terms.record <;> cases a <;> simp [row,e]

theorem amount_eq (v : Int) :
    (row s a).amount = some v ↔ ∃ n, s.difference = some n ∧ n + (fee s : Int) = v := by
  cases e : s.difference <;> simp [row,e]

end Catalog

end Obligations.Audit.BookFill.Versions
