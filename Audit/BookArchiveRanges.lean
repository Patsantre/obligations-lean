import Audit.BookArchiveProduction
import Audit.BookVersionsReconcile
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

open Versions BookSuretyPayment Paragraphs
set_option maxHeartbeats 1600000
theorem unchangedRanges {s t : Source P r} (h : Preserved s t) (xs : Lawsuits String P) :
    (planOf t.book).low xs = (planOf s.book).low xs ∧
    (planOf t.book).high xs = (planOf s.book).high xs ∧
    query t.book xs (paragraph .suit) = query s.book xs (paragraph .suit) := by
  have a := t.book.before
  have b := t.book.after
  rw [h.payments,s.book.before] at a
  rw [h.payments,s.book.after] at b
  change atBalance t.book.p t.book.a t.book.b t.book.other
    (lo t.book.amount (summaryOf t.book.out t.book.cut t.book.day xs)) =
    atBalance s.book.p s.book.a s.book.b s.book.other
    (lo s.book.amount (summaryOf s.book.out s.book.cut s.book.day xs)) ∧
    atBalance t.book.p t.book.a t.book.b t.book.other
    (hi t.book.amount (summaryOf t.book.out t.book.cut t.book.day xs)) =
    atBalance s.book.p s.book.a s.book.b s.book.other
    (hi s.book.amount (summaryOf s.book.out s.book.cut s.book.day xs)) ∧
    (⟨paragraph .suit,PUnit.unit,docket t.book.out t.book.cut t.book.day t.book.amount xs⟩ : Question) =
    ⟨paragraph .suit,PUnit.unit,docket s.book.out s.book.cut s.book.day s.book.amount xs⟩
  simp only [h.payments,Except.ok.inj a,Except.ok.inj b,h.other,h.posted,h.date,h.day,h.amount,and_self]

variable (src next : I → Source P r) (edge : Portfolio.Links I)
  (scope : (I → Lawsuits String P) → Prop)

theorem ranges_frame (h : ∀ i, Preserved (src i) (next i)) :
    worldRanges (books next) edge scope ↔ worldRanges (books src) edge scope := by
  have low (i) (xs) := (unchangedRanges (h i) xs).1
  have high (i) (xs) := (unchangedRanges (h i) xs).2.1
  have suit (i) (xs) := (unchangedRanges (h i) xs).2.2
  unfold worldRanges Portfolio.consistent Portfolio.lower Portfolio.upper augmented copies books
  simp only [low,high,suit]

end Obligations.Audit.BookFill.ArchiveIntake
