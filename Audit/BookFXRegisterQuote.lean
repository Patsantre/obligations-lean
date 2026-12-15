import Audit.BookSiteRegisterComplete
import Audit.BookMediumReadings
namespace Obligations.Audit.BookFXRegister
open CurrencyClause CurrencyPayment CurrencyConsistency
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

structure Terms where
  clause : Clause
  nominal : Nat
  evidence : Evidence

inductive Quote where
  | gap
  | issue (why : Issue)
  | noClaim
  | pay (m : Medium) (units : Nat) (positive : 0 < units)
  deriving DecidableEq

def amount (m : Medium) (n : Nat) : Quote :=
  if h : 0 < n then .pay m n h else .noClaim

def sale (t : Terms) : Sale Nat Nat Price := ⟨1,2,3,⟨t.nominal,t.clause⟩⟩
abbrev Claim := Option (Except Issue (Option (Obligation Nat Amount)))
def claim : Quote → Claim
  | .gap => none
  | .issue i => some (.error i)
  | .noClaim => some (.ok none)
  | .pay m n _ => some (.ok (some ⟨2,1,.perform ⟨m,n⟩⟩))

theorem claimAmount (m : Medium) (n : Nat) :
    claim (amount m n) = some (.ok (Money.paymentDuty 2 1 (Amount.mk m) n)) := by
  cases n <;> simp [amount,claim,Money.paymentDuty]

theorem injective (x y : Quote) : claim x = claim y ↔ x = y := by
  cases x <;> cases y <;> simp [claim]

def selected (r : Reading) (v : Valuation) (e : Evidence) (u : DebtUnit) (d : Nat) :=
  match r,v.source with
  | .sarbash,.official =>
    match e.official u (v.date d) with
    | .centralBank value => some value
    | _ => none
  | _,_ => applicable r v e u d

theorem selectedExact (r : Reading) (v : Valuation) (e : Evidence) (u : DebtUnit) (d : Nat) :
    selected r v e u d = applicable r v e u d := by
  cases r with
  | plenum54 => rfl
  | sarbash =>
    cases v with
    | mk src date rounding =>
      cases src <;> try rfl
      change (match e.official u (date d) with
        | .centralBank value => some value | _ => none) = BookFX.select {} e u (date d)
      cases h : BookFX.select {} e u (date d) with
      | some k => rw [(BookFX.defaults ..).mp h]
      | none =>
        cases k : e.official u (date d) with
        | centralBank a => cases h.symm.trans ((BookFX.defaults ..).mpr k)
        | _ => rfl

def equivalent (r : Reading) (e : Evidence) (u : DebtUnit) (v : Valuation) (n d : Nat) : Quote :=
  if n = 0 then .noClaim else
    match selected r v e u d with
    | none => .issue .rateEvidenceMissing
    | some rate =>
      match (Nominal.whole n).quote rate v.rounding with
      | .error i => .issue i
      | .ok x => amount .rubles x

def quote (r : Reading) (t : Terms) (d : Nat) : Quote :=
  if t.nominal = 0 then .noClaim else
  match t.clause with
  | .rubles => amount .rubles t.nominal
  | .foreignPayment code .permittedByLaw _ => amount (.foreignCurrency code) t.nominal
  | .foreignPayment _ .undetermined _ => .issue .foreignClauseUndetermined
  | .foreignPayment _ .contractDoesNotSurvive _ => .issue .contractCannotBeAssumed
  | .equivalent u v => equivalent r t.evidence u v t.nominal d
  | .foreignDebtPaymentUnspecified code v
  | .foreignPayment code .invalidButContractSurvivesUnperformed v =>
      match r with
      | .sarbash => .gap
      | .plenum54 => equivalent r t.evidence (.foreignCurrency code) v t.nominal d

end Obligations.Audit.BookFXRegister
