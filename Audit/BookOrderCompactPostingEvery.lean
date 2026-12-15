import Audit.BookOrderCompactPostingAllDates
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

def lookupChange (xs : List Adjustment) (id : String) (cut : Moment) : Int × Int :=
  match latest id cut xs with
  | none => (0,0)
  | some x => (x.active,x.passive)

def toDate (r : Setoff.Result P) (id : String) (cut : Moment) :=
  (slice id cut r).foldl (fun u m => u + m.units) 0

def accurate (xs : List Adjustment) (r s : Setoff.Result P) :=
  ∀ x ∈ xs, x.active = (credited s x : Int) - credited r x ∧ x.passive = x.active

theorem everyDate (xs : List Adjustment) (r s : Setoff.Result P) (hr : covers xs r.entries)
    (hs : covers xs s.entries) (ok : accurate xs r s) (id : String) (cut : Moment) :
    let delta := (toDate s id cut : Int) - toDate r id cut
    lookupChange xs id cut = (delta,delta) := by
  have b := latest_best id cut xs
  simp only [lookupChange,toDate,slice_latest id cut xs r hr,slice_latest id cut xs s hs]
  cases e : latest id cut xs with
  | none => rfl
  | some x =>
    rw [e] at b
    obtain ⟨h,k⟩ := ok _ b.1
    exact Prod.ext h (k.trans h)

def exhaustive (a b : Snapshot P) (xs : List Adjustment) :
    Except (Damages.Issue String) Bool := do
  let r ← resultOf a
  let s ← resultOf b
  return includesDates xs r.entries && includesDates xs s.entries

theorem exhaustive_exact (a b : Snapshot P) (xs : List Adjustment) :
    exhaustive a b xs = .ok true ↔ ∃ r s, resultOf a = .ok r ∧ resultOf b = .ok s ∧
      covers xs r.entries ∧ covers xs s.entries := by
  cases h : resultOf a <;> cases k : resultOf b <;>
    simp [exhaustive,h,k,bind,Except.bind,pure,Except.pure,includes_exact]

end Posting
end History
end Obligations.Audit.FiniteConsistency
