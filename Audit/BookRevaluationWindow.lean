import Audit.BookRevaluationTrace

namespace Obligations.Audit.BookRevaluation
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookWires BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  (w : Book s B L)
open CurrencyPayment
variable (r : Profile)
variable (f : Side → Clause)
variable [DecidableEq P] (c : BookPayments.Contract) (episode : K)

abbrev Series := Nat → Position

section
variable (read : Nat → Except (Issue K) Position)
def collect : Nat → Except (Issue K) Series
  | 0 => (read 0).map fun z _ => z
  | n+1 => (collect n).bind fun prev =>
      (read (n+1)).map fun z k => if k ≤ n then prev k else z

theorem collect_exact (cut : Nat) (days : Series) :
    collect read cut = .ok days ↔ ∀ k, read (min k cut) = .ok (days k) := by
  induction cut generalizing days with
  | zero =>
    simp only [collect,Nat.min_zero]
    cases read 0 with
    | error err => simp [Except.map]
    | ok z =>
      simp only [Except.map,Except.ok.injEq]
      exact ⟨fun h k => congrFun h k,fun h => funext h⟩
  | succ n ih =>
    rw [collect]
    constructor
    · cases pre : collect read n with
      | error => intro b; contradiction
      | ok prev =>
        cases e : read (n+1) with
        | error => intro b; contradiction
        | ok z =>
          intro eq k
          cases eq
          by_cases le : k ≤ n
          · have p := (ih prev).mp pre k
            simpa [Nat.min_eq_left le,Nat.min_eq_left (show k ≤ n+1 by omega),le] using p
          · simpa [Nat.min_eq_right (show n+1 ≤ k by omega),le] using e
    · intro ok
      let prev := fun k => days (min k n)
      have pre : collect read n = .ok prev := by
        apply (ih _).mpr
        intro k
        have eq := ok (min k n)
        rw [Nat.min_eq_left (show min k n ≤ n+1 by omega)] at eq
        exact eq
      have e := ok (n+1)
      rw [Nat.min_self] at e
      rw [pre,e]
      apply congrArg (Except.ok (ε := Issue K))
      funext k
      by_cases le : k ≤ n
      · simp [prev,le,Nat.min_eq_left le]
      · have tail := ok k
        rw [Nat.min_eq_right (show n+1 ≤ k by omega)] at tail
        simp [le,Except.ok.inj (e.symm.trans tail)]
end

def window := collect (snapshotAt w r f)

def coherent (cut : Nat) (days : Series) :=
  ∀ k, certified w r f c episode (min k cut) (days k)

theorem iff_window (cut : Nat) (days : Series) :
    window w r f cut = .ok days ↔ coherent w r f c episode cut days := by
  have characterize : coherent w r f c episode cut days ↔
      ∀ k, snapshotAt w r f (min k cut) = .ok (days k) := by
    simp only [coherent,snapshot_exact w r f c episode]
  rw [characterize]
  clear characterize
  exact collect_exact ..

theorem daily_unique {cut : Nat} {xs ys : Series}
    (l : coherent w r f c episode cut xs) (p : coherent w r f c episode cut ys) : xs = ys :=
  funext fun k => unique w r f c episode (l k) (p k)

def base (start : Moment) (days : Series) (i : Side) : Nat → Option Nat
  | 0 => none
  | n+1 =>
    let amount := ((days n).debts i).principal
    if start.day ≤ n ∧ (s.contract i).dueDay ≤ n ∧ amount ≠ 0 then some amount else none

theorem base_exact {cut : Nat} {days : Series} (l : coherent w r f c episode cut days)
    (start : Moment) (i : Side) (n : Nat) (opened : start.day ≤ n)
    (due : (s.contract i).dueDay ≤ n) :
    ∃ z, snapshotAt w r f (min n cut) = .ok z ∧
      (base (s := s) start days i (n+1)).getD 0 = (z.debts i).principal ∧
      currencies (s := s) r f z (min n cut) := by
  exact ⟨days n,(snapshot_exact ..).mpr (l n),by
    simp [base,opened,due]; split <;> simp_all,
    final_price w r f c episode _ _ _ _ _ (l n).2⟩

end Obligations.Audit.BookRevaluation
