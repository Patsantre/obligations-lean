import Audit.BookOrderCompactPostingRead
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

def part (p : Pair P) (side : Bool) :=
  if side then p.item.activePart else p.item.passivePart

def key (p : Pair P) (side : Bool) : DebtId :=
  let t := if side then p.active else p.passive
  (t.contract,t.duty)

def pin (p : Pair P) (side : Bool) : Stamp :=
  ⟨key p side,p.item.effective,part p side,true⟩

theorem length_eq (p : Pair P) (side : Bool) :
    (part p side).hi - (part p side).lo = p.item.units := by
  cases side
  · exact (Setoff.equalExtinction p.item).2
  exact (Setoff.equalExtinction p.item).1

def total (sel : Setoff.Match → Bool) (side : Bool) : List (Pair P) → Nat
  | [] => 0
  | p :: ps => (if sel p.item then (part p side).hi - (part p side).lo else 0) +
      total sel side ps

theorem symmetric (sel : Setoff.Match → Bool) (ps : List (Pair P)) :
    total sel true ps = total sel false ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [total,total,ih,length_eq,length_eq]

private theorem append_filter (sel : Setoff.Match → Bool) (xs ys : List Setoff.Match) :
    (xs ++ ys).filter sel = xs.filter sel ++ ys.filter sel := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : sel x <;> simp [h,ih]

theorem sum_eq (sel : Setoff.Match → Bool) (side : Bool) (ps : List (Pair P)) (n : Nat) :
    (((ps.map Pair.item).reverse.filter sel).foldl (fun u m => u + m.units) n) =
      n + total sel side ps := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih =>
    rw [List.map_cons,List.reverse_cons,append_filter,List.foldl_append,ih,total,length_eq]
    cases h : sel p.item <;> simp [h] <;> omega

theorem applied (b : InputBook P) (r : Setoff.Result P) (ps : List (Pair P))
    (ok : agreesWithBook b r ps) (id : String) (side : Bool) :
    total (fun m => m.declaration == id) side ps = r.applied id := by
  have h := sum_eq (fun m => m.declaration == id) side ps 0
  rw [ok.2.1,List.reverse_reverse,Nat.zero_add] at h
  exact h.symm

def through (id : String) (cut : Moment) (m : Setoff.Match) :=
  m.declaration == id && !cut.before m.effective

def change (old new : List (Pair P)) (side : Bool) (sel : Setoff.Match → Bool) :=
  (total sel side new : Int) - total sel side old

theorem same_change (old new : List (Pair P)) (sel : Setoff.Match → Bool) :
    change old new true sel = change old new false sel := by
  rw [change,change,symmetric,symmetric]

end Posting
end History
end Obligations.Audit.FiniteConsistency
