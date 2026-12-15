import Audit.BookOrderFormCommonUnionAnswers
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace Common
open Timeline Timeline.Slices Timeline.Slices.Vouchers
namespace Union
namespace Calendar

variable {T : Type}

structure Cycle (f : Nat → T) where
  start : Nat
  period : Nat
  positive : 0 < period
  repeats : ∀ i, start ≤ i → f (i + period) = f i

def constant (v : T) : Cycle (fun _ => v) := ⟨0,1,by decide,fun _ _ => rfl⟩

structure Table (T : Type) where
  initial : List T
  head : T
  rest : List T

def Table.atDay (t : Table T) (n : Nat) : T :=
  if n < t.initial.length then (t.initial.get? n).getD t.head
  else let block := t.head :: t.rest
       ((block.get? ((n - t.initial.length) % block.length))).getD t.head

def Table.cycle (t : Table T) : Cycle t.atDay := by
  refine ⟨t.initial.length,(t.head :: t.rest).length,Nat.succ_pos _,?_⟩
  intro i h
  have e : i + (t.head :: t.rest).length - t.initial.length =
      i - t.initial.length + (t.head :: t.rest).length := by omega
  unfold Table.atDay
  rw [if_neg (by omega),if_neg (by omega)]
  simp only [e,Nat.add_mod_right]

variable {f g : Nat → T} (a : Cycle f) (b : Cycle g)

def limit := max a.start b.start + a.period + b.period

theorem beyond (same : ∀ i, i < limit a b → f i = g i) : f = g := by
  funext n
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    by_cases small : n < limit a b
    · exact same n small
    unfold limit at small
    have := a.positive
    have := b.positive
    let i := n - a.period - b.period
    have ha : a.start ≤ i := by omega
    have hb : b.start ≤ i := by omega
    have na : i + b.period + a.period = n := by omega
    have nb : i + a.period + b.period = n := by omega
    calc
      f n = f (i+b.period) := na ▸ a.repeats (i+b.period) (by omega)
      _ = g (i+b.period) := ih _ (by omega)
      _ = g i := b.repeats i hb
      _ = f i := (ih _ (by omega)).symm
      _ = f (i+a.period) := (a.repeats i ha).symm
      _ = g (i+a.period) := ih _ (by omega)
      _ = g n := by rw [← nb,b.repeats _ (by omega)]

end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
