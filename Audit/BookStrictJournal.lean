import Obligations.AssignedSetoff
namespace Obligations.Audit.BookStrict
open AssignedSetoff
open Surety (Moment)
open Subsidiary (Portion)
variable {P : Type} [DecidableEq P]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Input (P : Type) where
  book : Discharge.Book String P
  holder : P
  prior : Setoff.Result P
  asked : Portion
  assigned : Portion
  notice : Setoff.Notice P
  counter : Discharge.Duty String P
  basis : Moment
  cut : Moment

variable (x : Input P)

def recorded (reading : Reading) (boundary : Option Moment) :=
  postAtBoundary x.book x.holder x.prior x.asked x.assigned reading x.notice
    x.counter x.basis x.cut boundary

def strict (boundary : Option Moment) :=
  if boundary.any (fun t => !x.basis.before t) then .ok x.prior
  else recorded x .inclusive322 boundary

def lawful (r : Setoff.Result P) := Lawful x.book x.notice x.cut r

theorem preservation (h : lawful x x.prior) (boundary : Option Moment)
    (out : Setoff.Result P) (run : strict x boundary = .ok out) : lawful x out := by
  unfold strict at run
  split at run
  · exact Except.ok.inj run ▸ h
  · exact boundary_bar _ _ _ _ _ _ _ _ _ _ _ h _ run

theorem after (t : Moment) (later : t.before x.basis = true) :
    recorded x .inclusive322 (some t) = .ok x.prior := by
  have zero : eligible .inclusive322 x.notice x.counter x.basis x.cut (some t) = .ok 0 := by
    simp [eligible,ClaimTransfer.Defences.survives,Option.any,later]
    rfl
  simp [recorded,postAtBoundary,zero,bind,Except.bind,activePortion,intersect,pure,Except.pure]

theorem comparison (boundary : Option Moment) :
    strict x boundary =
      if boundary = some x.basis then .ok x.prior
      else recorded x .inclusive322 boundary := by
  cases boundary with
  | none => rfl
  | some t =>
    by_cases eq : t = x.basis
    · subst t
      simp [strict,Option.any,Moment.before]
    · have lt : x.basis.before t = true ∨ t.before x.basis = true := by
        cases e : x.basis
        cases t
        simp [Moment.before,e] at *
        omega
      rcases lt with h | h
      · simp [strict,Option.any,eq,h]
      · have ne : x.basis.before t = false := by simp [Moment.before] at *; omega
        simp [strict,Option.any,eq,ne,after x t h]
end Obligations.Audit.BookStrict
