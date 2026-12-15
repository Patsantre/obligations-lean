import Audit.BookCurrencyWindow

namespace Obligations.Audit.BookRevaluation
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookWires BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  (w : Book s B L)
open CurrencyPayment
variable (r : Profile)

structure Clause where
  terms : BookCurrency.Terms
  fix : Nat → Nat

def terms (f : Clause) (day : Nat) := BookCurrency.atDay f.terms f.fix day

def value (f : Clause) (day : Nat) (z : Balance) : Except CurrencyClause.Issue Nat :=
  if z.outstanding.numerator = 0 then .ok 0 else BookCurrency.quote r (terms f day) z

def deduct (f : Clause) (day : Nat) (z : Balance) (n : Nat) : Except CurrencyClause.Issue Balance :=
  if n = 0 then .ok z
  else match BookCurrency.rate r (terms f day) with
    | none => .error .rateEvidenceMissing
    | some k => z.credit ⟨.rubles,k,f.terms.rounding⟩ ⟨.rubles,n⟩

theorem currency (f : Clause) (day : Nat) (z : Balance) (i : Side) (n : Nat) :
    value r f day z = .ok n ↔
      Witness CurrencyConsistency.model (BookCurrency.assessAt (s := s) r (terms f day) i day z)
        (s.buyer,s.seller,⟨BookCurrency.rate r (terms f day),.ok n⟩) := by
  rw [BookCurrency.exact_result]
  simp [value,eq_comm]

theorem deduct_exact (f : Clause) (day : Nat) (z : Balance) (n p : Nat)
    (read : value r f day z = .ok n) (le : p ≤ n) :
    ∃ b, deduct r f day z p = .ok b ∧ value r f day b = .ok (n-p) ∧ b.excess = z.excess := by
  by_cases zero : p = 0
  · subst p
    exact ⟨z,rfl,read,rfl⟩
  unfold value BookCurrency.quote at read
  split at read
  · cases read; omega
  cases e : BookCurrency.rate r (terms f day) with
  | none => rw [e] at read; contradiction
  | some k =>
    rw [e] at read
    obtain ⟨b,step,quoted,cash⟩ := BookCurrency.credit z ⟨.rubles,k,f.terms.rounding⟩ n p read
    refine ⟨b,by simp [deduct,zero,e,step],?_,by rw [cash,Nat.sub_eq_zero_of_le le,Nat.add_zero]⟩
    unfold value
    split
    · rename_i empty
      exact (BookCurrency.quote_zero b k f.terms.rounding empty).symm.trans quoted
    · rw [BookCurrency.quote,e]
      exact quoted

structure Position where
  units : Side → Balance
  debts : Debts
  surplus : Side → Nat

variable (f : Side → Clause)
def opening : Position :=
  ⟨fun i => BookCurrency.initial (f i).terms,w.opening.debt,fun _ => 0⟩

def marked (a : Position) (day : Nat) :=
  ∀ i, value r (f i) day (a.units i) = .ok (a.debts i).principal

def reprice (a : Position) (day : Nat) : Except CurrencyClause.Issue Position := do
  let first ← value r (f .first) day (a.units .first)
  let second ← value r (f .second) day (a.units .second)
  return {a with debts := fun i =>
    {a.debts i with principal := match i with | .first => first | .second => second}}

theorem repriced {a b : Position} {day : Nat} (ok : reprice r f a day = .ok b) :
    marked r f b day ∧ b.units = a.units ∧ b.surplus = a.surplus ∧
    ∀ i, b.debts i = {a.debts i with principal := (b.debts i).principal} := by
  cases first : value r (f .first) day (a.units .first) <;>
    cases second : value r (f .second) day (a.units .second) <;>
    simp [reprice,first,second,bind,Except.bind,pure,Except.pure] at ok
  subst b
  refine ⟨?_,rfl,rfl,fun _ => rfl⟩
  intro i
  cases i <;> assumption

end Obligations.Audit.BookRevaluation
