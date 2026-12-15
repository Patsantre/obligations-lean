import Audit.BookClockTests
import Audit.BookThirdRegisterComplete
namespace Obligations.Audit.BookTermRegister
open PerformanceTerm ReciprocalPerformance BookClock BookReceipt RecipientPayment
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

structure Version where
  advance : Nat
  positive : 0 < advance
  cal : Calendar
  allowance : Allowance
  lastPay : Nat
  demand : UnilateralExercise.Delivery
  period : Allowance
  reasonable : Nat
  displaced : Bool

def dealOf (v : Version) : Exchange String Nat :=
  ⟨"К","Д",1,v.advance,by decide,v.positive,id,id⟩

abbrev Ledger := BookThirdRegister.Case
def flow (x : Ledger) (wide : Bool) : Route :=
  if wide then broad x.1.2.route else x.1.2.route

def rows (xs : List AmountOnDay) : Journal :=
  xs.map fun e => ⟨.customer,e.day,e.amount⟩

def journal (r : Route) :=
  if r.authority.bindsCreditor then rows [r.cash] else rows r.receipts

theorem sumRows (xs : List AmountOnDay) (d acc : Nat) :
    (rows xs).foldl (addAt .customer d) acc = acc + seen d xs := by
  induction xs generalizing acc with
  | nil => simp [rows,seen]
  | cons x xs ih =>
    change (rows xs).foldl (addAt .customer d) (addAt .customer d acc ⟨.customer,x.day,x.amount⟩) = _
    rw [ih]
    by_cases k : x.day ≤ d <;> simp [addAt,k,seen,Nat.add_assoc]

def received (x : Ledger) (w : Bool) (d : Nat) :=
  let e := BookReceiveRegister.entry x.1.2 d
  if w then e.liberal else e.shown

theorem suppliedExact (v : Version) (x : Ledger) (w : Bool) (d : Nat) :
    supplied (dealOf v) (journal (flow x w)) .customer d = min v.advance (received x w d) := by
  have other : (BookReceiveRegister.tender x.1.2).recipient ≠
      (BookRevaluation.frame BookWireTests.sales BookFill.ChargeTests.counter.before).seller := by
    change "получатель" ≠ "К"
    decide
  have c : received x w d = credit (flow x w) d (BookReceiveRegister.tender x.1.2) := by
    cases w <;> rfl
  rw [c]
  change min (1*v.advance) ((journal (flow x w)).foldl (addAt .customer d) 0) = _
  unfold journal credit
  cases (flow x w).authority.bindsCreditor <;> simp [sumRows,other,seen]

theorem stock (v : Version) (r : Route) (d : Nat) :
    remaining (dealOf v) (journal r) .provider d = 1 := by
  have no (xs : List AmountOnDay) :
      (rows xs).foldl (addAt .provider d) 0 = 0 := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  change 1 - min 1 ((journal r).foldl (addAt .provider d) 0) = 1
  unfold journal
  split <;> rw [no] <;> rfl

theorem posted (x : Ledger) (ok : BookReceiveRegister.fits x.1.2 = true)
    (w : Bool) (d : Nat) :
    let t := BookThirdRegister.chain x.1.2 x.2.basis d
    (if w then t.2 else t.1).used = received x w d := by
  have c := ((BookReceiveRegister.fitsExact _).mp ok).1
  have le := (flow_bounds (flow x w) (BookReceiveRegister.tender x.1.2) (Nat.le_refl d)).2
  have cash : (flow x w).cash = ⟨2,1500⟩ := by cases w <;> exact c
  rw [cash] at le
  have b : received x w d ≤ 1500 := by cases w <;> exact le
  have e := (BookThirdRegister.numerical x.2.basis (received x w d)).2.1.trans
    (Nat.min_eq_right (by omega))
  cases w <;> exact e

end Obligations.Audit.BookTermRegister
