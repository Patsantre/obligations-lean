import Audit.BookOrderShared
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
variable (j : Journal String P) (rows : List (Notice String))

def gross (d : Distribution) := d.toCreditor + d.toSurety + d.surplus

theorem gross_alloc (pool : Balances) (n : Nat) : gross (allocate pool n) = n := by
  simp only [gross,allocate]
  omega

structure Input (P : Type) where
  debt : Debt String
  paid : Nat
  cut : Moment
  day : Nat
  limit : Nat
  deal : Resale String P

structure Parsed (P : Type) [DecidableEq P] where
  p : ConsecutivePayments String P
  data : Summary String P
  n : Nat

variable (v : Input P)
def expected (p : ConsecutivePayments String P) (s : Summary String P) (n : Nat) : Events.Sale String :=
  ⟨debtOf p,p.suretyPayment.day,s.first.sold,v.day,allocate (Summary.pool p s) n⟩

def sameSale (x y : Events.Sale String) :=
  decide (x.debt = y.debt ∧ x.paymentDay = y.paymentDay ∧ x.sold = y.sold ∧
    x.reported = y.reported ∧ x.split = y.split)

theorem sameSale_exact (x y : Events.Sale String) : sameSale x y = true ↔ x = y := by
  cases x; cases y
  simp only [sameSale,decide_eq_true_eq,Events.Sale.mk.injEq]

def parse : Option (Parsed P) := do
  let p ← payment j v.debt v.paid
  let s ← calculate p rows v.cut v.day v.limit
  let x ← Events.saleAt j v.debt v.cut v.day
  let n := gross x.split
  if sameSale x (expected v p s n) then some ⟨p,s,n⟩ else none

def evidence (t : Parsed P) :=
  payment j v.debt v.paid = some t.p ∧
  calculate t.p rows v.cut v.day v.limit = some t.data ∧
  Events.saleAt j v.debt v.cut v.day = some (expected v t.p t.data t.n)

theorem parse_exact (t : Parsed P) : parse j rows v = some t ↔ evidence j rows v t := by
  constructor
  · intro h
    unfold parse at h
    cases hp : payment j v.debt v.paid with
    | none => simp [hp,bind,Option.bind] at h
    | some p =>
      cases hs : calculate p rows v.cut v.day v.limit with
      | none => simp [hp,hs,bind,Option.bind] at h
      | some s =>
        cases hx : Events.saleAt j v.debt v.cut v.day with
        | none => simp [hp,hs,hx,bind,Option.bind] at h
        | some x =>
          simp only [hp,hs,hx,bind,Option.bind] at h
          split at h
          · rename_i eq
            cases Option.some.inj h
            exact ⟨hp,hs,hx.trans (congrArg some ((sameSale_exact ..).mp eq))⟩
          contradiction
  rintro ⟨hp,hs,hx⟩
  have n : gross (expected v t.p t.data t.n).split = t.n := gross_alloc _ _
  simp only [parse,bind,Option.bind,hp,hs,hx,n,sameSale_exact,if_true]
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
