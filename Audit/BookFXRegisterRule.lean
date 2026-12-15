import Audit.BookFXRegisterQuote
namespace Obligations.Audit.BookFXRegister
open CurrencyClause CurrencyPayment CurrencyConsistency
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

theorem equivalentExact (r : Reading) (s : Sale Nat Nat Price) (hs : s.seller = 1)
    (hb : s.buyer = 2) (e : Evidence) (u : DebtUnit) (v : Valuation) (n d : Nat) :
    BookMedium.answer r s e (.equivalent u v) n d = claim (equivalent r e u v n d) := by
  by_cases z : n = 0
  · rw [z,BookMedium.closed]; rfl
  have base : BookMedium.answer r s e (.equivalent u v) n d =
      some (BookMedium.request s (evidenceFor r e) (.equivalent u v) n d) := by
    cases r <;> simp [BookMedium.answer,BookMedium.needsInterpretation]
  rw [base,equivalent,if_neg z,selectedExact]
  cases h : applicable r v e u d with
  | none =>
    simp [BookMedium.request,BookMedium.priced,claimOn,Clause.rule,PaymentRule.atPayment,
      rate_matches,h,Option.elim,claim,Nominal.whole,z,bind,Except.bind,pure,Except.pure]
  | some k =>
    cases q : (Nominal.whole n).quote k v.rounding <;>
      simp [BookMedium.request,BookMedium.priced,claimOn,Clause.rule,PaymentRule.atPayment,
        rate_matches,h,Option.elim,claim,claimAmount,
        show (Nominal.whole n).numerator ≠ 0 from z,q,bind,Except.bind,pure,Except.pure,hs,hb]
    exact (claimAmount _ _).symm

def answer (r : Reading) (t : Terms) (d : Nat) :=
  BookMedium.answer r (sale t) t.evidence t.clause t.nominal d

theorem answerExact (r : Reading) (t : Terms) (d : Nat) :
    answer r t d = claim (quote r t d) := by
  unfold answer quote
  by_cases z : t.nominal = 0
  · rw [if_pos z,z,BookMedium.closed]; rfl
  rw [if_neg z]
  have eq := equivalentExact r (sale t) rfl rfl t.evidence
  cases h : t.clause with
  | rubles =>
    cases r <;> simp [BookMedium.answer,BookMedium.needsInterpretation,BookMedium.rubles,claimAmount,sale]
  | equivalent u v => exact eq u v _ _
  | foreignDebtPaymentUnspecified c v =>
    cases r with
    | sarbash => simp [BookMedium.answer,z,BookMedium.needsInterpretation,claim]
    | plenum54 => exact (BookMedium.fallback ..).1.trans (eq _ _ _ _)
  | foreignPayment c f v =>
    cases f with
    | permittedByLaw => rw [BookMedium.direct]; exact (claimAmount _ _).symm
    | undetermined => exact BookMedium.unknown _ _ _ _ _ _ _ z
    | invalidButContractSurvivesUnperformed =>
      cases r with
      | sarbash => simp [BookMedium.answer,z,BookMedium.needsInterpretation,claim]
      | plenum54 => exact (BookMedium.fallback ..).2.trans (eq _ _ _ _)
    | contractDoesNotSurvive =>
      cases r <;> simp [BookMedium.answer,BookMedium.needsInterpretation,BookMedium.request,
        BookMedium.priced,claimOn,Clause.rule,claim,Nominal.whole,z,bind,Except.bind,pure,Except.pure]

theorem quoteExact (r : Reading) (t : Terms) (d : Nat) (q : Quote) :
    answer r t d = claim q ↔ q = quote r t d := by
  rw [answerExact,injective,eq_comm]

end Obligations.Audit.BookFXRegister
