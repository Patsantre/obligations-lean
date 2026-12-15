import Audit.BookOrderFormCommonUnionCalendarCourtValues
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
namespace Court
open Damages.DefaultInterest CurrencyClause
namespace Recovered

structure Sketch (P : Type) where
  key : Vouchers.Key
  time : Moment
  payee : Payee P
  gross : Nat
  scope : Option Subsidiary.Portion
  early : Option Bool
  credit : Option Nat

variable (s : Sketch P) (r : Vouchers.Record P)

def completeRow (b : Bool) (n : Nat) : Vouchers.Record P :=
  ⟨s.key,s.time,b,s.payee,s.gross,n,s.scope⟩

def agrees :=
  r.key = s.key ∧ r.time = s.time ∧ r.payee = s.payee ∧ r.gross = s.gross ∧ r.scope = s.scope ∧
  (∀ b, s.early = some b → r.early = b) ∧ (∀ n, s.credit = some n → r.credit = n)

def bits (b : Option Bool) := match b with
  | none => [false,true]
  | some v => [v]

def through : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: through n

theorem through_exact (k n : Nat) : k ∈ through n ↔ k ≤ n := by
  induction n with
  | zero => simp [through]
  | succ n ih => rw [through,List.mem_cons,ih]; omega

def creditsFor (n : Nat) (v : Option Nat) := match v with
  | none => through n
  | some k => if k ≤ n then [k] else []

theorem bits_exact (b : Bool) (v : Option Bool) :
    b ∈ bits v ↔ ∀ x, v = some x → b = x := by
  cases v <;> cases b <;> simp [bits]

theorem credits_exact (k n : Nat) (v : Option Nat) :
    k ∈ creditsFor n v ↔ k ≤ n ∧ ∀ x, v = some x → k = x := by
  cases v with
  | none => simp [creditsFor,through_exact]
  | some x =>
    by_cases h : x ≤ n
    · simp [creditsFor,h]; intro e; omega
    · simp [creditsFor,h]; omega

def variants := (bits s.early).bind fun b => (creditsFor s.gross s.credit).map (completeRow s b)

theorem variants_exact : r ∈ variants s ↔ agrees s r ∧ r.credit ≤ r.gross := by
  simp only [variants,Composition.member_bind,bits_exact,List.mem_map,credits_exact]
  constructor
  · rintro ⟨b,h,n,⟨bound,q⟩,rfl⟩
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,h,q⟩,bound⟩
  rintro ⟨⟨key,time,pay,gross,scope,a,b⟩,bound⟩
  refine ⟨_,a,_,⟨gross ▸ bound,b⟩,?_⟩
  cases r
  simp_all only [completeRow]

end Recovered
end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
