import Audit.BookNamedBondCommon
namespace Obligations.Audit.BookNamedBond
open Surety BookFill BookFill.ChargeTests Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def reroute (r : Route) (d : DemandFacts) : ConsecutivePayments String String :=
  {limited with demand := d, opening := {limited.opening with terms := {limited.opening.terms with route := r}}}

def exposure (r : Route) (d : DemandFacts) := min (r.available d 2000) 1500

theorem calculation (r : Route) (d : DemandFacts) :
    heard (reroute r d) ordinary = .ok (exposure r d) := by
  rcases d with ⟨reply,n,met⟩
  cases r with
  | solidary => rfl
  | agreedOrder => cases met <;> rfl
  | subsidiary =>
    cases reply <;> try rfl
    all_goals
      change Except.ok (min (0 + (min (2000 - n) 1500 - 0)) 1500) =
        (Except.ok (min (2000 - n) 1500) : Except EndIssue Nat)
      simp
      omega

theorem capped (d : DemandFacts) : exposure .subsidiary d = 1500 ↔
    (d.reply = .refused ∨ d.reply = .reasonableTimeExpired) ∧ d.directlyRecoverable ≤ 500 := by
  cases e : d.reply <;> simp [exposure,Route.available,Route.ready,e] <;> omega

theorem hidden (d : DemandFacts) :
    (heard (reroute .subsidiary d) ordinary = heard (reroute .solidary d) ordinary ∧
      Route.subsidiary.available d 2000 ≠ Route.solidary.available d 2000) ↔
      (d.reply = .refused ∨ d.reply = .reasonableTimeExpired) ∧
      0 < d.directlyRecoverable ∧ d.directlyRecoverable ≤ 500 := by
  rw [calculation,calculation,Except.ok.injEq,Ne,BookSecurityGaps.compare]
  change (exposure .subsidiary d = 1500 ∧ _) ↔ _
  rw [capped]
  by_cases h : d.reply = .refused ∨ d.reply = .reasonableTimeExpired
  · simp [h]
    omega
  simp [h]

end Obligations.Audit.BookNamedBond
