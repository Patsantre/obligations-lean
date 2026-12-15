import Audit.BookOrderCompactPostingAmounts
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

structure Probe (P : Type) where
  target : Discharge.Target String P
  cut : Moment
  unit : Nat

def cell (q : Probe P) := Portion.mk q.unit (q.unit + 1)
def field (q : Probe P) (v : Bool) : Stamp :=
  ⟨(q.target.contract,q.target.duty),q.cut,cell q,v⟩

variable (r : Setoff.Result P)
def outstanding (q : Probe P) :=
  r.remaining q.target q.cut (.part (cell q))

theorem atMostOne (q : Probe P) (n : Nat) (ok : outstanding r q = .ok n) : n ≤ 1 := by
  simp only [outstanding,Setoff.Result.remaining,Discharge.Book.remaining,bind,Except.bind] at ok
  cases hd : r.book.findDuty q.target with
  | error e => rw [hd] at ok; contradiction
  | ok d =>
    rw [hd] at ok
    cases hc : r.book.history q.target q.cut r.asOf with
    | error e => rw [hc] at ok; contradiction
    | ok c =>
      simp only [hc] at ok
      cases hp : d.range (.part (cell q)) with
      | error e => rw [hp] at ok; contradiction
      | ok p =>
        simp only [hp] at ok
        have eq : p = cell q := by
          simp only [Discharge.Duty.range] at hp
          split at hp <;> cases hp
          rfl
        subst p
        simp only [Delay.Case.position] at ok
        cases hv : c.boundedPosition (cell q) q.cut r.asOf with
        | error e => rw [hv] at ok; contradiction
        | ok v =>
          rw [hv] at ok
          cases ok
          have h := v.property
          simp only [cell] at h
          omega

def probe (q : Probe P) := (outstanding r q).map fun n => field q (n == 0)

def reflects (a : State) (q : Probe P) :=
  ∃ n, outstanding r q = .ok n ∧
    amount a (q.target.contract,q.target.duty) q.cut (cell q) + n = 1

theorem single (a : State) (q : Probe P) (n : Nat) (h : outstanding r q = .ok n) :
    states (field q (n == 0)) a ↔
      amount a (q.target.contract,q.target.duty) q.cut (cell q) + n = 1 := by
  have bound := atMostOne r q n h
  simp only [states,field,cell,amount,show q.unit+1-q.unit=1 by omega,unitSum,Nat.zero_add,Nat.add_zero]
  constructor
  · intro k
    simp only [k _ (Nat.le_refl _) (Nat.lt_succ_self _)]
    split <;> simp_all <;> omega
  intro k i l u
  have eq : i = q.unit := by omega
  subst i
  split at k <;> simp_all <;> omega

end Posting
end History
end Obligations.Audit.FiniteConsistency
