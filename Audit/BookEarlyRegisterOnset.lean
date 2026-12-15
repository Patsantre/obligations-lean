import Audit.BookEarlyRegisterShared
namespace Obligations.Audit.BookEarlyRegister
open PerformanceTerm TimingOfSale EarlyPerformanceConsistency Consistency
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
open BookTermRegister (Ledger start starts advance received notYet)

def denied (b : Bool) (e : Both) := e.map fun p =>
  decide ((if b then p.2 else p.1).timing = .earlyWithoutRight)
def flagged (b : Bool) (e : Both) := e.map fun p =>
  (if b then p.2 else p.1).review

theorem deniedExact (v : Version) (b : Bool) (d : Nat) (w : Window) :
    denied b (readAt v d (.determined w)) = some true ↔
      d < w.first ∧ (mode v b).permits = false := by
  cases b <;> unfold denied readAt <;> simp only [Option.map_some,Option.some.injEq,decide_eq_true_eq]
  all_goals
    simp only [Bool.false_eq_true,if_false,if_true,row,classify]
    split <;> split <;> simp_all <;> omega

theorem flaggedExact (v : Version) (b : Bool) (d : Nat) (s : Schedule) :
    flagged b (readAt v d s) = some true ↔
      v.accepted = false ∧ v.safe = true ∧ denied b (readAt v d s) = some true := by
  cases s <;> cases b <;> simp [flagged,denied,readAt,row,review,hearing,and_assoc]

variable (x : Ledger) (u : BookTermRegister.Version) (v : Version) (wide b : Bool) (d : Nat)
theorem onset :
    denied b (readAt v d (advance x u wide d)) = some true ↔
    start x u wide d = some d ∧ u.allowance ≠ .immediate ∧ (mode v b).permits = false := by
  unfold advance
  cases e : start x u wide d with
  | none => simp [Option.elim,readAt,denied]
  | some k =>
    have le := ((starts ..).mp e).1
    simp only [Option.elim,deniedExact,Option.some.injEq]
    cases u.allowance <;> simp [Allowance.window,Window.extendEnd,le,Nat.not_lt_of_ge le]
    rw [show d < k+1 ↔ k = d by omega]
    simp

theorem firstReached :
    start x u wide d = some d ↔ u.advance ≤ received x wide d ∧
      ∀ i, i < d → received x wide i < u.advance := by
  rw [starts,and_iff_right (Nat.le_refl d)]

theorem cannotRepeat (a : Nat) (lt : a < d) (paid : u.advance ≤ received x wide a) :
    denied b (readAt v d (advance x u wide d)) = some false := by
  have no : denied b (readAt v d (advance x u wide d)) ≠ some true := by
    intro e
    have h := (firstReached ..).mp ((onset ..).mp e).1
    exact Nat.not_lt_of_ge paid (h.2 a lt)
  have le : received x wide a ≤ received x wide d := by
    cases wide <;> exact (BookReceipt.flow_bounds _ (BookReceiveRegister.tender x.1.2) (Nat.le_of_lt lt)).1
  have ok : start x u wide d ≠ none := fun e =>
    Nat.not_lt_of_ge (Nat.le_trans paid le) ((notYet ..).mp e)
  unfold advance at *
  cases e : start x u wide d with
  | none => contradiction
  | some k =>
    rw [e] at no
    simp only [Option.elim,readAt,denied,Option.map,Option.some.injEq,ne_eq] at no ⊢
    exact Bool.eq_false_iff.mpr no

end Obligations.Audit.BookEarlyRegister
