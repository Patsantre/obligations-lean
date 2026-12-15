import Audit.BookSubrogationTiming
namespace Obligations.Audit.BookSubrogation
open Surety BookFill.Sales
variable {K P : Type} [DecidableEq K] [DecidableEq P]

inductive Event where
  | cash (amount : Nat)
  | collateral (amount : Nat)

def run (b : Balances) : List Event → Balances
  | [] => b
  | .cash n :: es => run (pay b n) es
  | .collateral n :: es => run (allocate b n).remaining es

def offered : List Event → Nat
  | [] => 0
  | .cash n :: es => n + offered es
  | .collateral _ :: es => offered es

def sold : List Event → Nat
  | [] => 0
  | .cash _ :: es => sold es
  | .collateral n :: es => n + sold es

def credited (b : Balances) : List Event → Nat
  | [] => 0
  | .cash n :: es => min n b.originalCreditor + credited (pay b n) es
  | .collateral n :: es => credited (allocate b n).remaining es

theorem admissible (b : Balances) (es : List Event) :
    credited b es ≤ offered es ∧ credited b es ≤ b.originalCreditor := by
  induction es generalizing b with
  | nil => simp [credited,offered]
  | cons e es ih =>
    cases e with
    | cash n =>
      have h := ih (pay b n)
      simp only [pay] at h
      simp only [offered,credited,pay,allocate]
      omega
    | collateral n =>
      have h := ih (allocate b n).remaining
      simp only [allocate] at h
      simp only [offered,credited,pay,allocate]
      omega

theorem compress (b : Balances) (es : List Event) :
    run b es = (allocate (pay b (credited b es)) (sold es)).remaining := by
  induction es generalizing b with
  | nil => simp [run,credited,sold,pay,allocate]
  | cons e es ih =>
    cases e with
    | cash n =>
      rw [run,ih]
      simp only [sold,credited,pay,allocate,Balances.mk.injEq]
      omega
    | collateral n =>
      have h := (admissible (allocate b n).remaining es).2
      rw [run,ih]
      simp only [sold,credited,pay,allocate,Balances.mk.injEq] at *
      omega

theorem all_orders (b : Balances) (sale cash n : Nat) :
    (∃ es, offered es = cash ∧ sold es = sale ∧ b.surety - (run b es).surety = n) ↔
      junior b sale 0 ≤ n ∧ n ≤ junior b sale cash := by
  rw [← spread]
  constructor
  · rintro ⟨es,rfl,rfl,rfl⟩
    refine ⟨credited b es,(admissible b es).1,?_⟩
    rw [compress,payout]
    simp only [allocate,pay]
    omega
  rintro ⟨x,h,rfl⟩
  refine ⟨[.cash x,.collateral sale,.cash (cash-x)],?_,by simp [sold],?_⟩
  · simp [offered]; omega
  simp only [run,pay,allocate,payout]
  omega

end Obligations.Audit.BookSubrogation
