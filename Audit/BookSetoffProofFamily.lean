import Audit.BookSetoffProofReview
import Audit.BookSetoffNoticeOutcome
namespace Obligations.Audit.BookSetoffProof
open AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open BookFill.Sales.Timed.OrderAudit.Timeline.Mixed.Proceedings
variable {P : Type} [DecidableEq P]

open Consistency Composition AssignedBar
variable {I : Type} [DecidableEq I]

def runAt (a : Input P I) :=
  let f := a.history
  assessOn f.price f.other f.basis f.notice a.reading.1 f.awareness a.reading.2

def family (P I : Type) [DecidableEq P] [DecidableEq I] :=
  { AssignedBar.model P I with
    admissible := fun a => reviewDate a ∧ ∃ o, produced a o }

theorem exact_review (a : Input P I) (date : reviewDate a) (o : Result P) :
    Witness (family P I) a o ↔ runAt a = .ok (some o) :=
  reviewed a o date

theorem joint (P I : Type) [DecidableEq P] [DecidableEq I] :
    JointlyRealizable (family P I) := by
  rintro a ⟨date,o,h⟩
  exact ⟨o,(exact_review a date o).mpr h⟩

theorem compatible (P I : Type) [DecidableEq P] [DecidableEq I] :
    Compatible (family P I) := joint_implies_compatible _ (joint P I)

theorem diagnostic (a : Input P I) (date : reviewDate a) :
    (¬∃ o, Witness (family P I) a o) ↔
      (∃ issue, runAt a = .error issue) ∨ runAt a = .ok none := by
  simp only [exact_review a date]
  cases runAt a with
  | error err => simp
  | ok opt => cases opt <;> simp

theorem all_reviews (a : Input P I) (date : a.history.notice.delivered = some a.cut)
    (o : Result P) :
    runAt a = .ok (some o) ↔
      ∀ seen : Moment, seen.before a.cut = false →
        ∀ z, Witness (family P I) {a with knownThrough := seen} z ↔ z = o := by
  constructor
  · intro h seen after z
    rw [exact_review {a with knownThrough := seen} ⟨date,after⟩]
    change runAt a = .ok (some z) ↔ z = o
    rw [h]
    simp [eq_comm]
  · intro h
    have w := (h a.cut (by simp [Moment.before]) o).mpr rfl
    exact (exact_review {a with knownThrough := a.cut} ⟨date,by simp [Moment.before]⟩ o).mp w

open BookFill BookReadings
theorem register {P I : Type} [DecidableEq P] [DecidableEq I]
    (f : Finale P) (t : Terms) (r : Profile) (x : FinalAnswers P)
    (a : Input P I) (date : reviewDate a) (seen : a.knownThrough = f.date)
    (book : a.history.other = f.book) (same : a.history.notice = f.notice)
    (expired : f.notice.active.limitationExpired.atTime f.date = some true)
    (w : Witness (family P I) a f.assignment) (sol : finalSolved f t r x) :
    f.assignment.notice = f.notice ∧ f.assignment.ledger.entries = [] ∧
    f.assignment.ledger.book.records = prior a.history ∧
    (x .posting).applied f.notice.id = 0 ∧ x .bar = [] ∧
    x .assigned = ((0,f.assignment.holderBefore) : Nat × Nat) := by
  have h := (reviewed _ _ date).mp w
  have denied := Setoff.activeLimitationBars _ _ expired
  rw [← same,← seen] at denied
  have nil := clean a f.assignment date h (by simp [seen,same,expired])
  have posted := (AssignedPosting.refused_iff a _ f.book h (by rw [book]) denied).mpr
    (by simp [Setoff.Result.applied,nil.1])
  obtain ⟨_,_,_,_,id,_⟩ := assessed_on a.history.price a.history.other a.history.basis
    a.history.notice a.reading.1 a.history.awareness a.reading.2 f.assignment h
  have ban := Setoff.barredNotice f.book _ _ (Setoff.activeLimitationBars _ _ expired)
  cases e : Setoff.evaluate f.book [f.notice] f.date with
  | error err => rw [e] at ban; contradiction
  | ok z =>
    have left : 2 * z.applied f.notice.id = 2 * (x .posting).applied f.notice.id :=
      (sol .posting).2 .entries f.notice.id _ ⟨.head _,z,e,rfl⟩
    rw [← same,← seen] at e
    have right : 2 * z.applied a.history.notice.id = 2 * f.assignment.ledger.applied a.history.notice.id :=
      posted.2 .entries a.history.notice.id _ ⟨.head _,z,e,rfl⟩
    rw [same] at right
    simp [Setoff.Result.applied,nil.1] at right
    have zero : z.applied f.notice.id = 0 := by unfold Setoff.Result.applied; omega
    have used : (x .assigned).1 = f.assignment.applied := (sol .assigned).1.1
    have sum : (x .assigned).1 + (x .assigned).2 = f.assignment.holderBefore := (sol .assigned).1.2.1
    have none := used.trans nil.2.2.1
    exact ⟨id.trans same,nil.1,nil.2.1,by omega,(sol .bar).1,Prod.ext none (by dsimp; omega)⟩
end Obligations.Audit.BookSetoffProof
