import Audit.BookOrderCompactPostingReview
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

theorem denied (b : Discharge.Book String P) (n : Setoff.Notice P) (seen : Moment)
    (bar : n.permitted seen = some false) :
    ∃ r, Setoff.evaluate b [n] seen = .ok r ∧ pairs r = [] ∧
      r.book.records = (Setoff.sourceBook b [n.id]).records ∧ r.applied n.id = 0 := by
  have h := Setoff.barredNotice b n seen bar
  cases e : Setoff.evaluate b [n] seen with
  | error err => rw [e] at h; contradiction
  | ok r =>
    rw [e] at h
    have empty : r.entries = [] := Except.ok.inj h
    have p : pairs r = [] := by simp [pairs,empty,extract]
    have k := (exactPairs (⟨b,[n],seen⟩ : InputBook P) r (Setoff.evaluate_paired _ _ _ _ e)).1
    rw [p] at k
    exact ⟨r,rfl,p,k.symm, by simp [Setoff.Result.applied,empty]⟩

structure Adjustment where
  id : String
  cut : Moment
  active : Int
  passive : Int

def accepts (old new : List (Pair P)) (x : Adjustment) :=
  decide (x.active = change old new true (through x.id x.cut) ∧
          x.passive = change old new false (through x.id x.cut))

def reconcile (a b : InputBook P) (xs : List Adjustment) :
    Except (Damages.Issue String) Bool := do
  let old ← read a
  let new ← read b
  return xs.all (accepts old new)

def credited (r : Setoff.Result P) (x : Adjustment) :=
  (r.entries.filter (through x.id x.cut)).foldl (fun u m => u + m.units) 0

theorem credit_eq (a : InputBook P) (r : Setoff.Result P)
    (ok : Setoff.evaluate a.book a.declarations a.seen = .ok r) (x : Adjustment) (side : Bool) :
    credited r x = total (through x.id x.cut) side (pairs r) := by
  have h := sum_eq (through x.id x.cut) side (pairs r) 0
  rw [(exactPairs a r (Setoff.evaluate_paired _ _ _ _ ok)).2.1,List.reverse_reverse,Nat.zero_add] at h
  exact h

theorem reconcile_exact (a b : InputBook P) (xs : List Adjustment) :
    reconcile a b xs = .ok true ↔ ∃ r s,
      Setoff.evaluate a.book a.declarations a.seen = .ok r ∧
      Setoff.evaluate b.book b.declarations b.seen = .ok s ∧
      ∀ x ∈ xs, x.active = (credited s x : Int) - credited r x ∧ x.passive = x.active := by
  cases ha : Setoff.evaluate a.book a.declarations a.seen with
  | error e => simp [reconcile,read,ha,bind,Except.bind,Except.map]
  | ok r =>
    cases hb : Setoff.evaluate b.book b.declarations b.seen with
    | error e => simp [reconcile,read,ha,hb,bind,Except.bind,Except.map]
    | ok s =>
      simp [reconcile,read,ha,hb,bind,Except.bind,Except.map,pure,Except.pure,accepts,change,
        ← credit_eq a r ha,← credit_eq b s hb]
      exact forall_congr' fun x => forall_congr' fun _ => by omega

end Posting
end History
end Obligations.Audit.FiniteConsistency
