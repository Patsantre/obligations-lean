import Audit.BookWirePosting

namespace Obligations.Audit.BookWires
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  (w : Book s B L)
variable (c : BookPayments.Contract) (h : Horizon)

theorem zero (d : Debt) (o : Priority) : (d.settle 0 o).remaining = d := by
  obtain ⟨j,k,l,valid⟩ := o
  cases j <;> cases k <;> cases l <;>
    simp [Debt.settle,Settlement.payPart,Debt.setAmount,Debt.amount]

def after (a : Debts) (i : Side) (n : Nat) :=
  ((a i).settle n (w.opening.charges i).priority).remaining

theorem step (a : Debts) (x : Row) (i : Side) (day : Nat) (xs : List Row)
    (le : x.day ≤ day) :
    after w a i (gross day i (x::xs)) = after w (update w a x) i (gross day i xs) := by
  by_cases side : x.side = i <;>
    simp [after,gross,le,side,update,WireBook.split]

theorem daily (day : Nat) (i : Side) (xs : List Row) (start : Moment) (a : Debts)
    (rs : List Record) (vis : ∀ x ∈ xs, x.day ≤ h.cut.day)
    (ok : run c h start (principal a) (project w a xs) = .ok rs) :
    (day < start.day → gross day i xs = 0) ∧
    count rs (fun r => byDay r i day) + (after w a i (gross day i xs)).principal =
      (a i).principal := by
  induction xs generalizing a start rs with
  | nil =>
    change Except.ok [] = Except.ok rs at ok
    cases ok
    simp [count,total,gross,after,zero]
  | cons x xs ih =>
    have early : h.cut.before (transfer w a x).stamp = false := by
      have le := vis x (.head _)
      simp [Moment.before,transfer,Nat.not_lt_of_ge le]
    rw [project,run] at ok
    simp only [early,Bool.false_eq_true,if_false] at ok
    split at ok
    · contradiction
    rename_i ord
    have le : start.day ≤ x.day := by simp [Moment.before,transfer] at ord; omega
    split at ok
    · contradiction
    rename_i p e
    let r : Record := ⟨_,p,e⟩
    change (run c h (transfer w a x).stamp (remaining r) (project w (update w a x) xs)).map
      (r :: ·) = .ok rs at ok
    have eq : remaining r = principal (update w a x) := next w c h a x p e
    rw [eq] at ok
    cases z : run c h (transfer w a x).stamp (principal (update w a x)) (project w (update w a x) xs) with
    | error => rw [z] at ok; contradiction
    | ok tail =>
      rw [z] at ok
      cases ok
      obtain ⟨no,bal⟩ := ih _ _ _ (List.forall_mem_cons.mp vis).2 z
      constructor
      · intro before
        have lt := Nat.lt_of_lt_of_le before le
        simp [gross,Nat.not_le_of_lt lt,no lt]
      · rw [BookPayments.cons]
        change (if x.day ≤ day then component p.shares i else 0) + _ + _ = _
        by_cases seen : x.day ≤ day
        · rw [if_pos seen,shares w c h a x p e,step w a x i day xs seen,Nat.add_assoc,bal]
          exact (Nat.add_comm ..).trans (part w a x i).symm
        · have empty := no (Nat.lt_of_not_ge seen)
          simp [empty,after,zero] at bal
          simp [gross,seen,empty,after,zero]
          omega

end Obligations.Audit.BookWires
