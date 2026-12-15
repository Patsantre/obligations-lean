import Audit.BookDoubtVerdict
namespace Obligations.Audit.BookDoubt
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open Surety (Moment)
open BookAnnex (file doc Ground Cause reason cost)
open BookUnified (ledger105 burden)
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

open IndependentGuarantee.Variation (File)
def inspected (v : Verdict) (known : Option Moment) (proof : Option Bool) :=
  Suspension.mk (act known proof) v true resume resume

theorem suspension (known : Option Moment) (proof : Option Bool) :
    suspensionAt file (plan known proof) start =
      .ok (some (inspected (expected known proof) known proof)) := by
  have g := grounds known proof
  let f := file
  let p := plan known proof
  let h := act known proof
  change (do
    let checks ← [⟨doubt,known,proof⟩].mapM (plausible file (BookBank.terms ledger105) BookAnnex.packet start)
    let why := if checks.contains .justified then .justified else
      if checks.contains .undetermined then .undetermined else .unjustified
    let clock ← (Examination.schedule f p.demand h.start).mapError GuaranteeResponse.Issue.review
    let within := match clock with
      | .running _ period => decide (h.start.day ≤ period.last)
      | _ => false
    let planned := h.duration.endAt h.start
    if planned.before h.start then throw .chronology
    let mut stop := planned
    if let some lift := h.lifted.filter (fun t => Variation.byTime t start) then
      if lift.before h.start then throw .chronology
      if lift.before planned then stop := lift
    return some (Suspension.mk h why within planned stop) : Except GuaranteeResponse.Issue _) = _
  unfold observed at g
  rw [List.mapM_cons,g]
  cases expected known proof <;> rfl

theorem action (known : Option Moment) (proof : Option Bool) :
    route known proof start = .ok (some (predicted (expected known proof))) := by
  unfold route handle
  rw [suspension]
  cases expected known proof <;> rfl

theorem held_iff (known : Option Moment) (proof : Option Bool) :
    route known proof start = .ok (some (.suspended debt resume)) ↔
    proof = some true ∧ ∃ t, known = some t ∧ Variation.byTime t start = true := by
  rw [action]
  cases known with
  | none =>
    cases proof with
    | none => simp [predicted,expected,Option.any]
    | some x => cases x <;> simp [predicted,expected,Option.any]
  | some t =>
    cases proof with
    | none => cases e : start.before t <;> simp [predicted,expected,Option.any,e,Variation.byTime]
    | some x => cases x <;> cases e : start.before t <;> simp [predicted,expected,Option.any,e,Variation.byTime]

end Obligations.Audit.BookDoubt
