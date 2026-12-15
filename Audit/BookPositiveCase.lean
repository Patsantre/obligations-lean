import Audit.BookPositiveReplace
namespace Obligations.Audit.BookPositive
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake

open BookCashOffsetTests (request post view)
open BookCashRaceTests (t)
open Examples (paperwork locked)

def loan (due : Nat) : Security.Installments String String :=
  ⟨"аванс","К","Д",1,150,[⟨due,150⟩],by simp,[]⟩

def claim (due cap : Nat) (expiry : ClaimTransfer.Statutory.Evidence) : BookCash.Offset String :=
  let d := loan due
  let schedule := Delay.Schedule.ofInstallments "возврат" "просрочка" d 4 t
  let active := Setoff.Claim.ofInstallments "возврат" "рубль" d
  {request with
    other := {duties := [⟨{schedule},true⟩]},
    notice := {request.notice with active := {active with limitationExpired := expiry},limit := some cap}}

def live := claim 3 150 (.decided false ⟨3,0⟩)
def observed := post live .sarbash2016

theorem values : view live .sarbash2016 = some (2000,700,150,550) := by rfl

theorem outcome :
    ∃ o, observed = .ok (some o) ∧ o.retained = 2000 ∧ o.holderBefore = 700 ∧
      o.applied = 150 ∧ o.holderRemaining = 550 := by
  have h : observed.toOption.join.map (fun o => (o.retained,o.holderBefore,o.applied,o.holderRemaining)) =
      some (2000,700,150,550) := values
  cases he : observed with
  | error => simp [he,Except.toOption] at h
  | ok v =>
    cases v with
    | none => simp [he,Except.toOption] at h
    | some o =>
      simp [he,Except.toOption] at h
      exact ⟨o,rfl,h⟩

def form (o : AssignedSetoff.Result String) (i : Idx) :=
  applyFile (paperwork i) ⟨live.other,live.notice,o⟩

theorem accepted (o : AssignedSetoff.Result String) (run : observed = .ok (some o)) :
    archive (form o) (locked false) version attached := by
  have old := (conservative105 ..).mp BookSetoffIntake.infinite105
  apply (replace_iff _ _ _ _ old.1 (fun _ => ⟨live.other,live.notice,o⟩) version attached).mpr
  refine ⟨?_,fun i j _ => rfl⟩
  rintro ⟨n,b⟩
  rw [exact_check]
  cases b <;> exact ⟨⟨t,rfl,rfl⟩,run⟩
end Obligations.Audit.BookPositive
