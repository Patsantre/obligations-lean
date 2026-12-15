import Audit.BookOrderCompactPostingIdentitySuccessionPathReplay
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds
namespace IdentityCheck
namespace Succession
namespace Path

variable (cut seen : Moment)
def dated : Deed P → Except Failure Bool
  | .assign .. | .jointSale .. => .ok true
  | .assume a facts t _ | .substitute _ a facts t _ =>
    match a.decide facts cut seen with
    | .error e => .error (.assumption e)
    | .ok now =>
      if cut.before t then .ok (decide (now.effective = none))
      else match a.decide facts t seen with
        | .error e => .error (.assumption e)
        | .ok atStart => .ok (decide (now = atStart))

def stable : Deed P → Prop
  | .assign .. | .jointSale .. => True
  | .assume a facts t _ | .substitute _ a facts t _ =>
    ∃ now, a.decide facts cut seen = .ok now ∧
      (if cut.before t then now.effective = none else a.decide facts t seen = .ok now)

theorem dated_exact (d : Deed P) : dated cut seen d = .ok true ↔ stable cut seen d := by
  cases d with
  | assign | jointSale => simp [dated,stable]
  | assume a f t x | substitute _ a f t x =>
    cases h : a.decide f cut seen <;> cases b : cut.before t <;>
      cases k : a.decide f t seen <;> simp [dated,stable,h,b,k,eq_comm]

def checkDates : List (Deed P) → Except Failure Bool
  | [] => .ok true
  | d :: ds => do
    let x ← dated cut seen d
    let y ← checkDates ds
    return x && y

theorem dates_exact (ds : List (Deed P)) : checkDates cut seen ds = .ok true ↔
    ∀ d ∈ ds, stable cut seen d := by
  induction ds with
  | nil => simp [checkDates]
  | cons d ds ih =>
    rw [List.forall_mem_cons,← ih,← dated_exact]
    cases h : dated cut seen d <;> cases k : checkDates cut seen ds <;>
      simp [checkDates,h,k,bind,Except.bind,pure,Except.pure]

variable (f : File P)
def visible := f.deeds.filter fun d => !cut.before (date d)

def run : Except Failure (Layout P) :=
  match checkDates cut seen f.deeds with
  | .error e => .error e
  | .ok false => .error .dateMismatch
  | .ok true => replay f.source seen f.character (initial f.source) (visible cut f)

def explains (a : Layout P) :=
  (∀ d ∈ f.deeds, stable cut seen d) ∧
    Valid f.source seen f.character (initial f.source) (visible cut f) a

theorem run_exact (a : Layout P) : run cut seen f = .ok a ↔ explains cut seen f a := by
  rw [run,explains,← dates_exact,← replay_exact]
  cases h : checkDates cut seen f.deeds with
  | error => simp
  | ok b => cases b <;> simp

end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
