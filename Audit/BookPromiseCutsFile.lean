import Audit.BookDischargeCutsComplete
import Audit.BookPromiseFinal
namespace Obligations.Audit.BookPromiseCuts
open IndependentGuarantee BookPromise
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable {K P : Type} [DecidableEq K] [DecidableEq P]

variable (d : Document K P) (t : Surety.Terms K P) (u : Surety.Debt K P) (currency : K)

def matchesFile :=
  d.id == t.id && d.secured == some u.id && d.principal == some u.debtor &&
  t.selects u.id u.debtor u.creditor && d.beneficiary == some u.creditor &&
  d.guarantor == some t.surety && d.subject == .money currency

inductive Path where
  | independent | surety
  deriving DecidableEq

def route : Option Path :=
  if matchesFile d t u currency then
    if d.issuerKind = .other then
      match d.review with
      | .ok (.suretyRules _) => some .surety
      | _ => none
    else
      match d.review with
      | .ok (.independent _) => some .independent
      | _ => none
  else none

theorem routeExact (p : Path) :
    route d t u currency = some p ↔ matchesFile d t u currency = true ∧
      ((p = .surety ∧ d.issuerKind = .other) ∨ (p = .independent ∧ complete d)) := by
  rw [← review_iff, independent]
  by_cases kind : d.issuerKind = .other
  · cases p <;> simp [route,kind,other d kind]
  by_cases bad : d.writing.medium = .oral ∨ d.writing.reliableTerms = false
  · simp [route,kind,writing d kind bad]
  cases e : d.review with
  | error _ => simp [route,kind,e]
  | ok r => cases r <;> cases p <;> simp [route,kind,e]

variable (day paid : Nat) (readout : Feed K)

def capped (base : Nat) : Option Nat :=
  match d.quantity with
  | none => some base
  | some q => (q.eval readout day).map fun n => min base (n-paid)

theorem capExact (x base n : Nat) :
    capped d day paid (fill readout x) base = some n ↔
    n = (d.quantity.elim base fun q => min base (value readout day x q - paid)) := by
  cases h : d.quantity <;> simp [capped,h,evaluates,Option.elim,eq_comm]

theorem equalCaps (base reduced : Nat) (le : reduced ≤ base) (q : Quantity K)
    (h : d.quantity = some q) (x : Nat) :
    capped d day paid (fill readout x) base = capped d day paid (fill readout x) reduced ↔
      base = reduced ∨ value readout day x q ≤ paid + reduced := by
  simp [capped,h,evaluates]
  omega

end Obligations.Audit.BookPromiseCuts
