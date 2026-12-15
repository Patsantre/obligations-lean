import Audit.BookSetoffIntakeCheck
import Audit.BookIntakeAllWorlds
import Audit.BookIntakeFormTests
namespace Obligations.Audit.BookSetoffIntake
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]

open Consistency Composition
variable (f : Finale P) (e : Evidence P T)

def inputAt (cut : Moment) : AssignedBar.Input P T :=
  ⟨⟨e.price,f.book,e.basis,f.notice,e.awareness⟩,cut,f.date,(.sarbash2016,e.early)⟩

def supported :=
  ∃ cut, BookSetoffProof.reviewDate (inputAt f e cut) ∧
    Witness (BookSetoffProof.family P T) (inputAt f e cut) f.assignment

theorem supported_exact : inspect f e = none ↔ supported f e := by
  rw [exact_check]
  constructor
  · rintro ⟨⟨cut,hit,le⟩,run⟩
    have date : BookSetoffProof.reviewDate (inputAt f e cut) := ⟨hit,le⟩
    exact ⟨cut,date,(BookSetoffProof.exact_review _ date _).mpr run⟩
  rintro ⟨cut,date,w⟩
  exact ⟨⟨cut,date⟩,(BookSetoffProof.exact_review _ date _).mp w⟩

theorem identity (h : supported f e) :
    f.assignment.notice = f.notice ∧ f.assignment.basis = e.basis := by
  obtain ⟨_,run⟩ := (exact_check ..).mp ((supported_exact ..).mpr h)
  obtain ⟨_,_,_,_,same,source,_⟩ := assessed_on e.price f.book e.basis f.notice
    .sarbash2016 e.awareness e.early f.assignment run
  exact ⟨same,source⟩

def linked (x : FinalAnswers P) :=
  f.assignment.notice = f.notice ∧ f.assignment.ledger.entries = [] ∧
  f.assignment.ledger.book.records = (Setoff.sourceBook f.book [f.notice.id]).records ∧
  (x .posting).applied f.notice.id = 0 ∧ x .bar = [] ∧
  x .assigned = ((0,f.assignment.holderBefore) : Nat × Nat)

theorem linked_all (t : Terms) (ok : FinalOK f sarbash) (h : supported f e) :
    (∃ x, finalSolved f t sarbash x) ∧
    ∀ x, finalSolved f t sarbash x → linked f x := by
  obtain ⟨cut,date,w⟩ := h
  exact ⟨final_exists f t sarbash (final_valid f t sarbash ok),
    fun x sol => BookSetoffProof.register f t sarbash x (inputAt f e cut)
      date rfl rfl rfl ok.expires w sol⟩
end Obligations.Audit.BookSetoffIntake
