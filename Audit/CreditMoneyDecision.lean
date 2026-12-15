import Audit.CreditMoneyDifference

namespace Obligations.Audit.CreditMoneyDecision
open CreditMoneyRegistry CreditMoneyVersions CreditMoneyTransitions CreditMoneyReplay
open CreditMoneyDifference Surety
variable {P I : Type} [DecidableEq P] {keys : I → Discharge.Target String P}

inductive Issue (I : Type) where
  | dates (prev current : Moment)
  | shortage (time : Moment) (key : I) (carried available : Nat)

def check (ids : List I) : Version keys → CreditMoneySeries.Balance I →
    List (Version keys) → Option (Issue I)
  | _,_,[] => none
  | x,d,y::ys =>
    if x.frame.time.before y.frame.time then
      match ids.find? (fun i => decide (before y.frame i < d i)) with
      | some i => some (.shortage y.frame.time i (d i) (before y.frame i))
      | none => check ids y (carry d y) ys
    else some (.dates x.frame.time y.frame.time)

private theorem noneFound (p : I → Bool) (ids : List I) :
    ids.find? p = none ↔ ∀ i ∈ ids, p i = false := by
  induction ids with
  | nil => simp
  | cons i ids ih =>
    cases h : p i <;> simp [List.find?,ih,h]

theorem pass (ids : List I) (all : ∀ i, i ∈ ids) (x : Version keys)
    (d : CreditMoneySeries.Balance I) (ys : List (Version keys)) :
    check ids x d ys = none ↔ Ordered x ys ∧ fits d ys := by
  induction ys generalizing x d with
  | nil => simp [check,Ordered,fits]
  | cons y ys ih =>
    let p := fun i => decide (before y.frame i < d i)
    have e : ids.find? p = none ↔ ∀ i, d i ≤ before y.frame i := by
      rw [noneFound]
      simp [p,all,Nat.not_lt]
    rw [check,Ordered,fits]
    cases x.frame.time.before y.frame.time with
    | false => simp
    | true =>
      cases f : ids.find? p with
      | none =>
        have ok := e.mp f
        simp only [p] at f
        simp [f,ih,ok]
      | some i =>
        have bad : ¬ ∀ i, d i ≤ before y.frame i := fun ok => by
          rw [e.mpr ok] at f
          contradiction
        simp only [p] at f
        simp [f,bad]

theorem exact (ids : List I) (all : ∀ i, i ∈ ids) (x : Version keys) (ys : List (Version keys)) :
    check ids x (fun _ => 0) ys = none ↔ ∃ v, joint .whole x (due x.frame) ys v :=
  (pass ids all x _ ys).trans (whole x ys).symm

end Obligations.Audit.CreditMoneyDecision
