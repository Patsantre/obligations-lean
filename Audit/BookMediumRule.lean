import Audit.BookRewardTests
import Audit.BookFXPolicy
namespace Obligations.Audit.BookMedium
open CurrencyClause CurrencyPayment
variable {P A : Type}

def priced (s : Sale P A Price) (t : Clause) : Sale P A Price :=
  {s with price := {s.price with terms := t}}

def request (s : Sale P A Price) (e : Evidence) (t : Clause) (n day : Nat) :=
  claimOn (priced s t) e ⟨.whole n,0⟩ day

theorem nominal (s : Sale P A Price) (e : Evidence) (n day : Nat) (m : Medium)
    (t : Clause) (h : t.rule = .ok (.nominal m)) :
    request s e t n day = .ok (Money.paymentDuty s.buyer s.seller (Amount.mk m) n) := by
  by_cases z : n = 0 <;>
    simp [request,priced,claimOn,Nominal.whole,z,h,PaymentRule.atPayment,Rate.one,
      Nominal.quote,Rate.quote,Nat.mod_one,Money.paymentDuty,bind,Except.bind,pure,Except.pure]

theorem rubles (s : Sale P A Price) (e : Evidence) (n day : Nat) :
    request s e .rubles n day =
      .ok (Money.paymentDuty s.buyer s.seller (Amount.mk .rubles) n) :=
  nominal s e n day _ _ rfl

theorem permitted (s : Sale P A Price) (e : Evidence) (n day : Nat) (code : String)
    (v : Valuation) :
    request s e (.foreignPayment code .permittedByLaw v) n day =
      .ok (Money.paymentDuty s.buyer s.seller (Amount.mk (.foreignCurrency code)) n) :=
  nominal s e n day _ _ rfl

theorem pending (s : Sale P A Price) (e : Evidence) (n day : Nat) (code : String)
    (v : Valuation) (pos : n ≠ 0) :
    request s e (.foreignPayment code .undetermined v) n day =
      .error .foreignClauseUndetermined := by
  simp [request,priced,claimOn,Nominal.whole,pos,Clause.rule,pure,Except.pure,bind,Except.bind]

theorem distinct (s : Sale P A Price) (e : Evidence) (n day : Nat) (code : String)
    (v : Valuation) :
    request s e (.foreignPayment code .permittedByLaw v) n day =
      request s e .rubles n day ↔ n = 0 := by
  rw [permitted,rubles]
  by_cases z : n = 0 <;> simp [Money.paymentDuty,z]

end Obligations.Audit.BookMedium
