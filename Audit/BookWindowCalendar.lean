import Audit.BookWindowDates
namespace Obligations.Audit.BookWindow
open AssignedSetoff BookStrict
open Surety (Moment)
variable {P : Type} [DecidableEq P]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (x : Input P)
def events :=
  x.basis :: x.counter.case.schedule.opens ::
    (((x.notice.activeCalendar x.counter).toOption.getD []).map Delay.Entry.when)

def add (cut : Moment) (reading : Reading) (t : Moment) (n : Nat) (p : Delay.Entry) :=
  if !cut.before p.when && (reading == .plenum54 || p.when.before t) then n+p.amount else n

theorem fold (cut : Moment) (reading : Reading) (a b : Moment) (rows : List Delay.Entry)
    (same : ∀ p ∈ rows, agrees a b p.when) (n : Nat) :
    rows.foldl (add cut reading a) n = rows.foldl (add cut reading b) n := by
  induction rows generalizing n with
  | nil => rfl
  | cons p ps ih =>
    have eq : add cut reading a n p = add cut reading b n p := by
      simp [add,(same p (by simp)).2]
    simp only [List.foldl_cons,eq]
    exact ih (fun q h => same q (by simp [h])) _

theorem amount_eq (reading : Reading) (a b : Moment)
    (same : ∀ q ∈ events x, agrees a b q) :
    eligible reading x.notice x.counter x.basis x.cut (some a) =
      eligible reading x.notice x.counter x.basis x.cut (some b) := by
  have basis := (same x.basis (by simp [events])).1
  have opened := (same x.counter.case.schedule.opens (by simp [events])).1
  simp only [eligible,ClaimTransfer.Defences.survives,Option.any,basis,opened,(same x.basis (by simp [events])).2]
  cases x.notice.active.term <;> try rfl
  all_goals
    cases cal : x.notice.activeCalendar x.counter with
    | error e => rfl
    | ok rows =>
      have stable : ∀ p ∈ rows, agrees a b p.when := by
        intro p hp
        apply same
        simp [events,cal,Except.toOption,List.mem_map]
        exact .inr (.inr ⟨p,hp,rfl⟩)
      have eq := fold x.cut reading a b rows stable 0
      unfold add at eq
      simp at eq
      simp [bind,Except.bind,Except.mapError,pure,Except.pure,eq]
end Obligations.Audit.BookWindow
