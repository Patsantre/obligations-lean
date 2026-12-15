import Audit.BookPromiseCutsFile
namespace Obligations.Audit.BookPromiseCuts
open IndependentGuarantee BookPromise
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (d : Document K P) (t : Surety.Terms K P) (u : Surety.Debt K P) (currency : K)
variable (day : Nat) (journal : List (Surety.Receipt K)) (feed : Feed K)
local notation "Paid" => Surety.received journal day (fun receipt => receipt.under = some t.id)

theorem rawExact (same : matchesFile d t u currency = true)
    (base : Nat) (ok : t.amount day [u] journal = .ok base) (x : Nat) :
    suretyAmount (.suretyRules d) t u day journal currency (fill feed x) =
    .ok (d.quantity.elim base fun q => min base (value feed day x q - Paid)) := by
  simp [matchesFile] at same
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩,g⟩,h⟩ := same
  cases q : d.quantity <;> by_cases z : base = 0 <;>
    simp [suretyAmount,a,b,c,e,f,g,h,ok,q,z,Except.mapError,bind,Except.bind,
      pure,Except.pure,evaluates,Option.elim]
  rfl

def compareAmounts (x demand : Nat) : Option (Path × Nat × Nat) := do
  let p ← route d t u currency
  match p with
  | .independent =>
    let q ← d.quantity
    let n ← q.eval (fill feed x) day
    return (p,n,n)
  | .surety =>
    let _ ← (t.amount day [u] journal).toOption
    let old ← (suretyAmount (.suretyRules d) t u day journal currency (fill feed x)).toOption
    let n ← capped d day Paid (fill feed x) demand
    return (p,old,n)

def result (x demand : Nat) (p : Path) (old n : Nat) :=
  matchesFile d t u currency = true ∧
  ((p = .independent ∧ complete d ∧ ∃ q, d.quantity = some q ∧
      value feed day x q = n ∧ old = n) ∨
   (p = .surety ∧ d.issuerKind = .other ∧ ∃ base, t.amount day [u] journal = .ok base ∧
      old = d.quantity.elim base (fun q => min base (value feed day x q - Paid)) ∧
      n = d.quantity.elim demand (fun q => min demand (value feed day x q - Paid))))

theorem exactResult (x demand : Nat) (p : Path) (old n : Nat) :
    compareAmounts d t u currency day journal feed x demand = some (p,old,n) ↔
    result d t u currency day journal feed x demand p old n := by
  have si := routeExact d t u currency .surety
  have gi := routeExact d t u currency .independent
  simp at si gi
  cases r : route d t u currency with
  | none =>
    simp [r] at si gi
    by_cases m : matchesFile d t u currency = true
    · simp [compareAmounts,r,result,m,si m,gi m]
    simp [compareAmounts,r,result,m]
  | some k =>
    cases k with
    | independent =>
      obtain ⟨m,h⟩ := gi.mp r
      have a := h.1
      cases e : d.quantity <;> cases p <;>
        simp [compareAmounts,r,result,m,h,a,e,evaluates] <;> omega
    | surety =>
      obtain ⟨m,h⟩ := si.mp r
      have a : ¬ complete d := fun c => c.1 h
      cases e : t.amount day [u] journal with
      | error _ => simp [compareAmounts,r,result,m,h,a,e,Except.toOption]
      | ok base =>
        have raw := rawExact d t u currency day journal feed m base e x
        cases p <;> cases eq : d.quantity <;>
          simp [compareAmounts,r,result,m,h,a,e,raw,Except.toOption,capped,eq,evaluates,Option.elim,eq_comm]

end Obligations.Audit.BookPromiseCuts
