import Audit.BookSalesPlan
namespace Obligations.Audit.BookFill.Sales
open Consistency Composition BookReadings BookChronology Identity
open Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}

structure Lot where
  id : Nat
  sold : Moment
  proceeds : Nat
  deriving DecidableEq

def allocate (b : Balances) (n : Nat) : Distribution :=
  ⟨min n b.originalCreditor,min (n - b.originalCreditor) b.surety,
    n - (b.originalCreditor + b.surety),⟨b.originalCreditor - n,b.surety - (n - b.originalCreditor)⟩⟩

theorem priority (b : Balances) (n : Nat) (terms : Terms) :
    b.distribute n (choose sarbash terms .priority) = .ok (allocate b n) := by
  change b.distribute n .originalFirst = _
  unfold Balances.distribute allocate
  dsimp only
  split
  · omega
  simp only [bind,Except.bind,pure,Except.pure,Except.ok.injEq,Distribution.mk.injEq,Balances.mk.injEq]
  have j : min n (b.originalCreditor + b.surety) - b.originalCreditor =
      min (n - b.originalCreditor) b.surety := by omega
  rw [j]
  have c : min n (b.originalCreditor + b.surety) - min (n - b.originalCreditor) b.surety =
      min n b.originalCreditor := by omega
  rw [c]
  omega

def add (x y : Distribution) : Distribution :=
  ⟨x.toCreditor + y.toCreditor,x.toSurety + y.toSurety,x.surplus + y.surplus,y.remaining⟩

theorem successive (b : Balances) (x y : Nat) :
    add (allocate b x) (allocate (allocate b x).remaining y) = allocate b (x+y) := by
  simp only [add,allocate,Distribution.mk.injEq,Balances.mk.injEq]
  omega

def total : List Lot → Nat
  | [] => 0
  | x :: xs => x.proceeds + total xs

def splitAll (b : Balances) : List Lot → Distribution
  | [] => ⟨0,0,0,b⟩
  | x :: xs => let d := allocate b x.proceeds
               add d (splitAll d.remaining xs)

theorem split_exact (b : Balances) (xs : List Lot) :
    splitAll b xs = allocate b (total xs) := by
  induction xs generalizing b with
  | nil => cases b; simp [allocate,splitAll,total]
  | cons x xs ih =>
    simp only [splitAll,total,ih,successive]

theorem conserved (b : Balances) (xs : List Lot) (terms : Terms) :
    let d := splitAll b xs
    b.distribute (total xs) (choose sarbash terms .priority) = .ok d ∧
    d.toCreditor + d.toSurety + d.surplus = total xs ∧
    d.toCreditor + d.remaining.originalCreditor = b.originalCreditor ∧
    d.toSurety + d.remaining.surety = b.surety := by
  rw [split_exact]
  exact ⟨priority _ _ _,distributionConserves _ _ _ _ (priority _ _ terms)⟩

end Obligations.Audit.BookFill.Sales
