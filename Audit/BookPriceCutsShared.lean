import Audit.BookPriceCutsFlow
import Audit.BookPriceCutsCondition
namespace Obligations.Audit.BookPriceCuts
open ClaimTransfer ClaimTransfer.Bargain BookAssetCuts BookPaperCuts BookDateCuts
open Surety (Moment)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (law early pass : Bool) (n m x y d z : Nat)

def observed (l e p : Bool) (total amount due excess unpaid remit : Nat) : Prop :=
  match settle (contract total) (papers amount) last with
  | .ok (v,.contract,doc) =>
    v.balance = some due ∧ v.excess = some excess ∧
    match compose normal doc origin (prior l e p) (evidence 2 6) last last with
    | .ok (.identified .futureAcquisition t,c) =>
      t = tick 3 ∧
      match statement c with
      | .ok (5,b,_,some receipt) =>
        b = unpaid ∧ BookRemit.Feasible (contract total).collections [receipt] remit
      | _ => False
    | _ => False
  | _ => False

theorem rangeOf :
    BookRemit.Feasible .all [lot early pass] z ↔
    (if pass then z = 0 else if early then z = 1 else z ≤ 1) := by
  rw [BookRemit.exact]
  cases early <;> cases pass <;>
    simp [BookRemit.bound,lot,AtOld.owed,AtOld.forwarded,CollectionRule.share] <;> omega

theorem compute :
    observed law early pass n m x y d z ↔
    (n + y = m + x ∧ (x = 0 ∨ y = 0)) ∧ debt early pass = d ∧
    (if pass then z = 0 else if early then z = 1 else z ≤ 1) := by
  simp only [observed,booked,formation,ledger,true_and]
  rw [← and_assoc,restore]
  exact and_congr_right fun _ => and_congr_right fun _ => rangeOf early pass z

def shared (i j k h : Bool) (s : Sequence) (l e p : Bool) (total amount due excess unpaid remit : Nat) :=
  BookDateCuts.shared i j k h s l 3 2 6 .registered 9 ∧
  observed l e p total amount due excess unpaid remit ∧
  calendar total amount ≠ .ok (.paidPrice,.ok (some (tick 3)))

def accept (e p : Bool) (total amount due excess unpaid remit : Nat) :=
  decide ((total + excess = amount + due ∧ (due = 0 ∨ excess = 0)) ∧ debt e p = unpaid ∧
    (if p then remit = 0 else if e then remit = 1 else remit ≤ 1))

theorem decision105 :
    BookPriceCuts.accept early pass n m x y d z = true ↔
      BookPriceCuts.shared part objected intact yes seq law early pass n m x y d z := by
  rw [BookPriceCuts.accept,decide_eq_true_eq,BookPriceCuts.shared,compute,
      and_iff_right (BookDateCuts.examples105 part objected intact yes seq law).1,
      and_iff_left (distinct n m).1]

end Obligations.Audit.BookPriceCuts
