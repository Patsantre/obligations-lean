import Audit.BookCurrencyTerms

namespace Obligations.Audit.BookCurrency
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookWires BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  (w : Book s B L)
variable (c : BookPayments.Contract) (h : Horizon)
variable (start : Moment) (rs : List Record) (r : Profile)
local notation "b₀" => principal (Accounts.debt (Book.opening w))
local notation "A" => BookReadings.assess (BookPayments.date h) r

open CurrencyClause CurrencyPayment


def payments (i : Side) (day : Nat) :=
  (rs.map fun x => byDay x i day).filter (fun n => decide (n ≠ 0))

theorem sum (i : Side) (day : Nat) :
    (payments rs i day).foldr (· + ·) 0 = count rs (fun x => byDay x i day) := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    rw [BookPayments.cons,← ih]
    by_cases zero : byDay x i day = 0 <;> simp [payments,List.filter,zero]

variable (f : Terms)
def replay (i : Side) (day : Nat) :=
  match rate r f with
  | none => Except.error CurrencyClause.Issue.rateEvidenceMissing
  | some k => applyRows ⟨.rubles,k,f.rounding⟩ (initial f) (payments rs i day)

def priced (i : Side) :=
  quote r f (initial f) = .ok (w.opening.debt i).principal

theorem quote_zero (z : Balance) (k : Rate) (m : Rounding)
    (zero : z.outstanding.numerator = 0) : z.outstanding.quote k m = .ok 0 := by
  rw [quote_iff,zero]
  have pos := Nat.mul_pos k.positiveDebt z.outstanding.positive
  cases m <;> simp [quoted] <;> omega

variable (compiled : compile c h start (principal w.opening.debt) (events w h) = .ok rs)

theorem daily_claim (book : Nat → Accounts s) (l : WireBook.Ledger w book)
    (i : Side) (p : priced w r f i) (day : Nat) :
    ∃ z, replay rs r f i day = .ok z ∧ z.excess = 0 ∧
      Witness CurrencyConsistency.model (assessAt (s := s) r f i day z)
        (s.buyer,s.seller,⟨rate r f,.ok ((book (min day h.cut.day)).debt i).principal⟩) := by
  have ok := compiled
  unfold compile at ok
  split at ok
  · contradiction
  have bal := (BookWires.daily w c h day i _ start _ rs (in_cut w _ w.rows) ok).2
  rw [gross_eq,← sum] at bal
  have eq : (payments rs i day).foldr (· + ·) 0 +
      ((book (min day h.cut.day)).debt i).principal = (w.opening.debt i).principal := by
    rw [exact_balance w _ _ l]
    exact bal
  unfold priced quote at p
  cases e : rate r f with
  | none => rw [e] at p; contradiction
  | some k =>
    rw [e] at p
    obtain ⟨z,run,due,extra⟩ := credits (initial f) ⟨.rubles,k,f.rounding⟩
      (w.opening.debt i).principal (payments rs i day) p
    rw [← eq,Nat.add_sub_cancel_left] at due
    refine ⟨z,by rw [replay,e]; exact run,?_,?_⟩
    · change z.excess = 0 + _ at extra
      omega
    · rw [exact_result]
      rw [e]
      have hq : quote r f z = .ok ((book (min day h.cut.day)).debt i).principal := by
        rw [quote,e]
        exact due
      split
      · rename_i empty
        rw [quote,e] at hq
        have zero := (quote_zero z k f.rounding empty).symm.trans hq
        rw [Except.ok.inj zero]
      · rw [hq]

end Obligations.Audit.BookCurrency
