import Audit.BookRevaluation

namespace Obligations.Audit.BookRevaluation
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookWires BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  (w : Book s B L)
open CurrencyPayment
variable (r : Profile)
variable (f : Side → Clause)

def settle (a : Position) (x : Row) :=
  (a.debts x.side).settle x.amount (w.opening.charges x.side).priority

def replace (a : Position) (x : Row) (b : Balance) : Position :=
  ⟨fun i => if x.side = i then b else a.units i, update w a.debts x,
    fun i => a.surplus i + if x.side = i then (settle w a x).unapplied else 0⟩

def book (a : Position) (x : Row) : Except CurrencyClause.Issue Position :=
  (deduct r (f x.side) x.day (a.units x.side) (paymentPart w a.debts x)).map (replace w a x)

def settled (a : Position) (x : Row) (z : Position) :=
  marked r f z x.day ∧ z.debts = update w a.debts x ∧
  (∀ i, (z.units i).excess = (a.units i).excess) ∧
  (∀ i, x.side ≠ i → z.units i = a.units i ∧ z.surplus i = a.surplus i) ∧
  z.surplus x.side = a.surplus x.side + (x.amount - (a.debts x.side).total) ∧
  (z.debts x.side).total + x.amount + a.surplus x.side =
    (a.debts x.side).total + z.surplus x.side

theorem post (a : Position) (x : Row) (ok : marked r f a x.day) :
    ∃ z, book w r f a x = .ok z ∧ settled w r f a x z := by
  obtain ⟨b,e,q,cash⟩ := deduct_exact r _ _ _ _ (paymentPart w a.debts x)
    (ok x.side) (Nat.sub_le ..)
  refine ⟨replace w a x b,by rw [book,e]; rfl,?_,rfl,?_,?_,?_,?_⟩
  · intro i
    by_cases same : x.side = i
    · subst i
      rw [paymentPart,Nat.sub_sub_self (bound w a.debts x)] at q
      simpa only [replace,if_true] using q
    · simpa [replace,update,same] using ok i
  · intro i
    by_cases same : x.side = i
    · subst i; simpa [replace] using cash
    · simp [replace,same]
  · intro i ne
    simp [replace,ne]
  · simp [replace,settle,(lastInLine ..).2]
  · have bal := settlementConserves (a.debts x.side) x.amount (w.opening.charges x.side).priority
    simp only [replace,update,settle,if_true]
    omega

def cap (n : Nat) := (n+99)/100

def frame (s : Sales K P I) (a : Position) : Sales K P I :=
  {s with first := {s.first with priceRubles := max s.first.priceRubles (cap (a.debts .first).principal)}
          second := {s.second with priceRubles := max s.second.priceRubles (cap (a.debts .second).principal)}}

def charges (a : Position) (i : Side) : Charges :=
  ⟨(a.debts i).costs,(a.debts i).useInterest,(a.debts i).delayInterest,(w.opening.charges i).priority⟩

def snapshot (a : Position) : Accounts (frame s a) :=
  ⟨⟨principal a.debts,by simp only [frame,principal,cap]; omega,
    by simp only [frame,principal,cap]; omega⟩,charges w a .first,charges w a .second⟩

theorem preserved (a : Position) (i : Side) :
    (snapshot w a).debt i = a.debts i ∧
    ((snapshot w a).charges i).priority = (w.opening.charges i).priority ∧
    ((frame s a).contract i).id = (s.contract i).id ∧
    ((frame s a).contract i).dueDay = (s.contract i).dueDay := by
  cases i <;> exact ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookRevaluation
