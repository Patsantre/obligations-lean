import Audit.BookPositiveCase
namespace Obligations.Audit.BookPositive
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake

open BookCashOffsetTests (normalized joint certified run remaining)
open Examples (locked)
def actual := (normalized live .sarbash2016).get (by rfl)

theorem continuation : joint live .sarbash2016 actual := by
  let pair := (run actual).get (by rfl)
  exact certified live .sarbash2016 actual ⟨rfl,by decide,by decide,by decide⟩ (by decide)
    rfl (by decide) pair.1 pair.2 rfl rfl

theorem residual : remaining actual = some (300,200,some 200) := by rfl

theorem run_actual : observed = .ok (some actual) := by rfl

theorem totals :
    actual.retained = 2000 ∧ actual.holderBefore = 700 ∧ actual.applied = 150 ∧
    actual.holderRemaining = 550 := by
  obtain ⟨o,h,amounts⟩ := outcome
  exact Option.some.inj (Except.ok.inj (h.symm.trans run_actual)) ▸ amounts

theorem live105 :
    archive (form actual) (locked false) version attached ∧
    ¬BookSetoffIntake.solution (form actual) (locked false) version attached ∧
    joint live .sarbash2016 actual ∧ remaining actual = some (300,200,some 200) ∧
    ∀ i, let z := form actual i
      (∃ x, solves z.fin evidence z.terms x) ∧
      ∀ x, solves z.fin evidence z.terms x →
        (x .posting).applied z.fin.notice.id = 150 ∧
        SetoffPostingConsistency.volume z.fin.notice.id (x .posting).book.records = 300 ∧
        x .assigned = ((150,550) : Nat × Nat) := by
  have ok := accepted actual run_actual
  refine ⟨ok,?_,continuation,residual,?_⟩
  · intro wrong
    have h := ((conservative105 ..).mp wrong).2 (15,false)
    change some false = some true at h
    contradiction
  intro i
  obtain ⟨found,all⟩ := all_rows _ _ _ _ ok i
  refine ⟨found,fun x hx => ?_⟩
  obtain ⟨p,_,used,left,_,vol⟩ := all x hx
  have first : (x .assigned).1 = 150 := used.trans totals.2.2.1
  exact ⟨p.trans first,vol.trans (congrArg (2 * ·) first),Prod.ext first (left.trans totals.2.2.2)⟩
end Obligations.Audit.BookPositive
