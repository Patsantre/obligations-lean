import Audit.BookCurrencyDaily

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
variable (f : Terms) (fix : Nat → Nat) (i : Side) (day : Nat)

def atDay (n : Nat) := {f with fixing := fix n}

def variableRows : List Record → Balance → Except CurrencyClause.Issue Balance
  | [],z => .ok z
  | x::xs,z =>
    let amount := byDay x i day
    if amount = 0 then variableRows xs z
    else match rate r (atDay f fix x.file.cut.day) with
      | none => .error .rateEvidenceMissing
      | some k => (z.credit ⟨.rubles,k,f.rounding⟩ ⟨.rubles,amount⟩).bind (variableRows xs)

def evaluate := variableRows r f fix i day rs (initial f)

def demand : Except CurrencyClause.Issue Nat :=
  (evaluate rs r f fix i day).bind fun z =>
    if z.outstanding.numerator = 0 then .ok 0 else quote r (atDay f fix day) z

theorem fixed_apply (k : Rate) (ok : rate r f = some k) (z : Balance) :
    variableRows r f (fun _ => f.fixing) i day rs z =
      applyRows ⟨.rubles,k,f.rounding⟩ z (payments rs i day) := by
  induction rs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    rw [variableRows]
    have eq : atDay f (fun _ => f.fixing) x.file.cut.day = f := rfl
    by_cases zero : byDay x i day = 0
    · simp [payments,List.filter,zero,ih]
    · simp [payments,List.filter,zero,eq,ok,applyRows]
      simp [payments] at ih
      exact congrArg (Except.bind _) (funext ih)

theorem exact_demand (n : Nat) :
    demand rs r f fix i day = .ok n ↔
      ∃ z, evaluate rs r f fix i day = .ok z ∧
        Witness CurrencyConsistency.model (assessAt (s := s) r (atDay f fix day) i day z)
          (s.buyer,s.seller,⟨rate r (atDay f fix day),.ok n⟩) := by
  unfold demand
  cases evaluate rs r f fix i day with
  | error err => simp [Except.bind]
  | ok z =>
    simp [Except.bind,exact_result,eq_comm]

def check (n : Nat) : Except CurrencyClause.Issue Bool :=
  (demand rs r f fix i day).map fun amount => decide (amount = n)

theorem check_exact (n : Nat) :
    check rs r f fix i day n = .ok true ↔ demand rs r f fix i day = .ok n := by
  unfold check
  cases demand rs r f fix i day <;> simp [Except.map]

end Obligations.Audit.BookCurrency
