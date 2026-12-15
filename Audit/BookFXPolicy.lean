import Audit.BookCurrencyCredit
namespace Obligations.Audit.BookFX
open Consistency

open CurrencyClause CurrencyPayment CurrencyConsistency BookCurrency

structure Policy where
  source : Source := .official
  fixing : Nat → Nat := id

def terms (p : Policy) : Valuation := ⟨p.source,p.fixing,.exact⟩
def select (p : Policy) := applicable .sarbash (terms p)

def probe (s : Source) (d : Nat) : Evidence :=
  ⟨fun _ n => if s = .official ∧ d = n then .centralBank .one else .missing,
   fun t _ n => if s = t ∧ d = n then .proven .one else .undetermined⟩

theorem detects (p : Policy) (u : DebtUnit) (day : Nat) (s : Source) (d : Nat) :
    select p (probe s d) u day = some .one ↔ s = p.source ∧ d = p.fixing day := by
  cases p with
  | mk src f =>
    cases src <;> cases s <;> by_cases hd : d = f day <;>
      simp [select,applicable,terms,probe,hd,officialRate]

theorem distinguish (p q : Policy) (u : DebtUnit) (day : Nat) :
    (∀ e, select p e u day = select q e u day) ↔
      p.source = q.source ∧ p.fixing day = q.fixing day := by
  constructor
  · intro h
    rw [← detects q u day, ← h]
    exact (detects ..).mpr ⟨rfl,rfl⟩
  rintro ⟨a,b⟩ e
  simp only [select,terms,applicable,a,b]

theorem defaults (e : Evidence) (u : DebtUnit) (day : Nat) (r : Rate) :
    select {} e u day = some r ↔ e.official u day = .centralBank r := by
  cases h : e.official u day <;> simp [select,terms,applicable,officialRate,h]

def same (r t : Rate) := r.paymentUnits*t.debtUnits = t.paymentUnits*r.debtUnits

theorem exact_at (a : Nominal) (r : Rate) (n : Nat) :
    a.quote r .exact = .ok n ↔ a.numerator*r.paymentUnits = n*(r.debtUnits*a.denominator) :=
  quote_iff ..

theorem same_quotes (r t : Rate) :
    (∀ a : Nominal, ∀ n, a.quote r .exact = .ok n ↔ a.quote t .exact = .ok n) ↔ same r t := by
  constructor
  · intro h
    have e := (h (.whole (r.debtUnits*t.debtUnits)) (r.paymentUnits*t.debtUnits)).mp
    simp only [exact_at,Nominal.whole,Nat.mul_one] at e
    have l := e (by ac_rfl)
    apply Nat.eq_of_mul_eq_mul_left t.positiveDebt
    calc
      _ = (r.paymentUnits*t.debtUnits)*t.debtUnits := Nat.mul_comm ..
      _ = _ := l.symm
      _ = _ := by ac_rfl
  intro eq a n
  unfold same at eq
  have mul (x y k : Nat) (pos : 0 < k) : x = y ↔ x*k = y*k :=
    ⟨congrArg (· * k),Nat.eq_of_mul_eq_mul_right pos⟩
  rw [exact_at,exact_at,mul _ _ _ t.positiveDebt,mul (a.numerator*t.paymentUnits) _ _ r.positiveDebt,
    Nat.mul_assoc a.numerator,eq,Nat.mul_assoc a.numerator]
  apply iff_of_eq
  congr 1
  ac_rfl

end Obligations.Audit.BookFX
