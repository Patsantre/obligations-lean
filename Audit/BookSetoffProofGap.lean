import Audit.BookSetoffProofTests
namespace Obligations.Audit.BookSetoffProof
open AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open BookFill.Sales.Timed.OrderAudit.Timeline.Mixed.Proceedings
variable {P : Type} [DecidableEq P]

open Consistency Composition
open BookSetoffNotice (day)
open ClaimTransfer.Statutory (Evidence)
variable {I : Type} [DecidableEq I]

theorem retained_gap (a : AssignedBar.Input P I) (date : a.history.notice.delivered = some a.cut)
    (issue : Issue) (err : runAt a = .error issue)
    (seen : Moment) (later : seen.before a.cut = false) :
    runAt {a with knownThrough := seen} = .error issue ∧
    ¬∃ o, Witness (family P I) {a with knownThrough := seen} o :=
  ⟨err,(diagnostic {a with knownThrough := seen} ⟨date,later⟩).mpr (.inl ⟨issue,err⟩)⟩

private theorem fail_at (a : AssignedBar.Input Nat Setoff.Subject) (e : Issue)
    (err : amount a = .error e) : runAt a = .error e := by
  unfold amount at err
  cases h : runAt a <;> simp [h,Except.map] at err ⊢
  exact err

theorem explicit_gap (v : Bool) :
    let a := test (.decided v ⟨20,1⟩)
    a.history.notice.active.limitationExpired.atTime a.cut = none ∧
    a.history.notice.active.limitationExpired.atTime a.knownThrough = some v ∧
    runAt a = .error (.history (.factNeeded "offset")) ∧
    ¬∃ o, Witness (family Nat Setoff.Subject) a o := by
  let a := test (.decided v ⟨20,1⟩)
  have e : runAt a = .error (.history (.factNeeded "offset")) := by
    apply fail_at
    cases v
    · exact boundary.2.1
    · exact boundary.2.2.2
  exact ⟨rfl,rfl,e,(diagnostic a ⟨rfl,rfl⟩).mpr (.inl ⟨_,e⟩)⟩

private theorem success_at (a : AssignedBar.Input Nat Setoff.Subject) (ok : amount a = .ok (some (55,20))) :
    ∃ o, runAt a = .ok (some o) ∧ o.applied = 55 ∧ o.holderRemaining = 20 := by
  unfold amount at ok
  cases h : runAt a with
  | error => simp [h,Except.map] at ok
  | ok v =>
    cases v with
    | none => simp [h,Except.map] at ok
    | some o =>
      simp [h,Except.map] at ok
      exact ⟨o,rfl,ok⟩

theorem nonempty :
    ∃ a, (family Nat Setoff.Subject).admissible a ∧ a.cut.before a.knownThrough = true ∧
      a.history.notice.passive.limitationExpired.atTime a.cut = some true ∧
      ∃ o, Witness (family Nat Setoff.Subject) a o ∧ o.applied = 55 ∧ o.holderRemaining = 20 := by
  let a := test (.decided false (day 20))
  obtain ⟨o,run,ok⟩ := success_at a boundary.1
  have date : reviewDate a := ⟨rfl,rfl⟩
  exact ⟨a,⟨date,o,run⟩,rfl,rfl,o,(exact_review a date o).mpr run,ok⟩
end Obligations.Audit.BookSetoffProof
