import Audit.BookPositiveRest
namespace Obligations.Audit.BookPositive
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake

open Paragraphs
variable (f : Finale P) (e : Evidence P T) (t : Terms)

def checkedAt (cut : Moment) :=
  {inputAt f e cut with knownThrough := cut}

def execution :=
  ∃ cut, f.notice.delivered = some cut ∧ f.date.before cut = false ∧
    AssignedExecution.shared (checkedAt f e cut) f.assignment ∧
    Witness (BookSetoffProof.family P T) (inputAt f e cut) f.assignment

theorem execution_exact : execution f e ↔ supported f e := by
  constructor
  · rintro ⟨cut,h,d,_,w⟩
    exact ⟨cut,⟨h,d⟩,w⟩
  rintro ⟨cut,date,w⟩
  exact ⟨cut,date.1,date.2,(AssignedExecution.exact (checkedAt f e cut) _ ⟨date.1,rfl⟩).mpr
    ((BookSetoffProof.exact_review _ date _).mp w),w⟩

def solves (x : FinalAnswers P) :=
  execution f e ∧
  (∀ i, ordinary i → Witness (finalCell P i).model (finalRequest f t sarbash i) (x i)) ∧
  x .posting = f.assignment.ledger ∧ x .bar = f.assignment.ledger.entries ∧
  (f.notice.active.limitationExpired.atTime f.date = some true →
    Witness (finalCell P .bar).model (finalRequest f t sarbash .bar) (x .bar))

theorem exists_iff (ok : Ready f sarbash) :
    (∃ x, solves f e t x) ↔ inspect f e = none := by
  rw [supported_exact,← execution_exact]
  constructor
  · exact fun ⟨_,h⟩ => h.1
  intro exec
  have ordinaryResult (i : FinalKey) (h : ordinary i) :=
    (finalCell P i).registered.realizable (entry (finalRoot i)).proved
      (finalRequest f t sarbash i) (admissible f sarbash t ok i h)
  let x : FinalAnswers P := fun i => match i with
    | .posting => f.assignment.ledger
    | .bar => f.assignment.ledger.entries
    | .support => (ordinaryResult .support (by simp [ordinary])).choose
    | .thing => (ordinaryResult .thing (by simp [ordinary])).choose
    | .risk => (ordinaryResult .risk (by simp [ordinary])).choose
    | .accord => (ordinaryResult .accord (by simp [ordinary])).choose
    | .assigned => (ordinaryResult .assigned (by simp [ordinary])).choose
    | .title => (ordinaryResult .title (by simp [ordinary])).choose
    | .novation => (ordinaryResult .novation (by simp [ordinary])).choose
    | .release => (ordinaryResult .release (by simp [ordinary])).choose
    | .endings => (ordinaryResult .endings (by simp [ordinary])).choose
  refine ⟨x,exec,?_,rfl,rfl,?_⟩
  · intro i h
    cases i <;> first | exact False.elim (h.1 rfl) | exact False.elim (h.2 rfl) |
      exact (ordinaryResult _ h).choose_spec
  intro expired
  obtain ⟨cut,date,w⟩ := (execution_exact ..).mp exec
  have nil := (BookSetoffProof.clean _ _ date ((BookSetoffProof.reviewed _ _ date).mp w)
    (by change f.notice.active.limitationExpired.atTime f.date ≠ some false; simp [expired])).1
  obtain ⟨rows,hw⟩ := SetoffAmountConsistency.barred_realizable
    (⟨(f.book,f.notice),f.date,f.date,()⟩ : Assessment _ Unit) expired
  have eq : rows = f.assignment.ledger.entries := (show rows = [] from hw.1).trans nil.symm
  subst rows
  exact hw
end Obligations.Audit.BookPositive
