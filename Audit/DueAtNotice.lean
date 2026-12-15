import Obligations.AssignedSetoff

namespace Obligations.Audit.DueAtNotice
open AssignedSetoff
open Surety (Moment)
open ClaimTransfer.Defences (survives)
variable {P : Type} (reading : Reading) (cut : Moment) (boundary : Option Moment)

def due (p : Delay.Entry) :=
  !cut.before p.when && (reading == .plenum54 || !boundary.any (fun t => !p.when.before t))

def amount (xs : List Delay.Entry) := ((xs.filter (due reading cut boundary)).map Delay.Entry.amount).foldr Nat.add 0

private theorem sum (xs : List Delay.Entry) (start : Nat) :
    xs.foldl (fun n p => if due reading cut boundary p then n + p.amount else n) start =
      start + amount reading cut boundary xs := by
  induction xs generalizing start with
  | nil => simp [amount]
  | cons p xs ih =>
    rw [List.foldl,ih]
    cases h : due reading cut boundary p <;> simp [amount,List.foldr,List.filter,h,Nat.add_assoc]

variable (n : Setoff.Notice P) (d : Discharge.Duty String P) (basis : Moment)

def excluded :=
  cut.before basis || !survives basis boundary ||
      (reading == .sarbash2016 && boundary.any (fun t => !basis.before t)) ||
    (reading != .plenum54 && !survives d.case.schedule.opens boundary)

def amountIs (v : Nat) : Prop :=
  if excluded reading cut boundary d basis then v = 0 else
    match n.active.term with
    | .onDemand _ | .noDeadline _ => v = d.case.schedule.units
    | .dated _ | .installments .. =>
      ∃ xs, n.activeCalendar d = .ok xs ∧ v = amount reading cut boundary xs

theorem computed (v : Nat) :
    eligible reading n d basis cut boundary = .ok v ↔ amountIs reading cut boundary n d basis v := by
  unfold eligible amountIs excluded
  dsimp only
  split
  · simp [pure,Except.pure,eq_comm]
  cases n.active.term <;> try simp [pure,Except.pure,eq_comm]
  all_goals
    cases n.activeCalendar d with
    | error err => simp [Except.mapError,bind,Except.bind,pure,Except.pure]
    | ok xs =>
      have total := sum reading cut boundary xs 0
      unfold due at total
      simp at total
      simp [Except.mapError,bind,Except.bind,total,pure,Except.pure]
      try exact eq_comm

end Obligations.Audit.DueAtNotice
