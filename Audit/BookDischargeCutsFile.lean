import Audit.BookDischargeCutsParts
namespace Obligations.Audit.BookDischargeCuts
open Surety Surety.Change Surety.Lifecycle Surety.Deadline
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable {K P : Type} [DecidableEq K] [DecidableEq P]

structure Facts (K P : Type) where
  signed : Date
  duration : Duration := .absent
  change : Option Amendment := none
  succession : Succession P := .none
  refusals : List (Refusal P) := []
  ending : EndEvent := .none
  filings : List (Submission K P) := []

def origin : Date := ⟨1,1,1,by decide⟩

variable (f : Facts K P) (r : RecoveryFile K P)

def tranche : Tranche :=
  ⟨1,⟨r.loan.principal,0,.fixed origin⟩,f.change,none,origin.serial⟩

def build : Except Problem (Loan K P) := do
  let l ← fromFile {r with loan := {r.loan with openedOn := origin.serial}} origin f.signed [tranche f r]
  return {l with succession := f.succession,refusals := f.refusals,endEvent := f.ending, filings := f.filings,duration := f.duration}

variable (d : DemandFacts) (loss : Impairment) (day : Nat)

def evaluate := (build f r).bind fun l => l.claims day d none (some (r.loan.id,loss))

inductive Status where
  | rejected (issue : Problem)
  | awaiting
  | ended
  | uncertain (fixed extra : Nat)
  | wrongParties
  | firm (amount : Nat)
  deriving DecidableEq

def inspect (o : Outcome P) : Status :=
  match o.standing with
  | .awaitingConsent => .awaiting
  | .ended => .ended
  | .continues =>
    let n := match o.onSurety with
      | none => some 0
      | some ⟨a,b,.perform x⟩ =>
        if a = r.terms.surety ∧ b = r.loan.creditor ∧ 0 < x then some x else none
      | _ => none
    match n with
    | none => .wrongParties
    | some x => if o.unresolved = 0 then .firm x else .uncertain x o.unresolved

def status := match evaluate f r d loss day with
  | .error e => Status.rejected e
  | .ok o => inspect r o

def firm (n : Nat) :=
  ∃ o, evaluate f r d loss day = .ok o ∧ o.standing = .continues ∧ o.unresolved = 0 ∧
    o.onSurety = Money.paymentDuty r.terms.surety r.loan.creditor id n

theorem inspectExact (o : Outcome P) (n : Nat) : inspect r o = .firm n ↔
    o.standing = .continues ∧ o.unresolved = 0 ∧
    o.onSurety = Money.paymentDuty r.terms.surety r.loan.creditor id n := by
  rcases o with ⟨a,b,z,u⟩
  cases u <;> simp only [inspect] <;> try simp
  cases b with
  | none => by_cases h : n = 0 <;> by_cases j : z = 0 <;> simp [Money.paymentDuty,h,j] <;> omega
  | some v =>
    rcases v with ⟨s,c,g⟩
    cases g with
    | perform x =>
      by_cases e : s = r.terms.surety ∧ c = r.loan.creditor ∧ 0 < x
      · obtain ⟨rfl,rfl,h⟩ := e
        by_cases m : n = 0 <;> by_cases j : z = 0 <;> simp [h,Money.paymentDuty,m,j] <;> omega
      · by_cases m : n = 0 <;> simp [e,Money.paymentDuty,m]
        intro _ hs hc h
        exact e ⟨hs,hc,by omega⟩
    | _ => by_cases m : n = 0 <;> simp [Money.paymentDuty,m]

theorem firmExact (n : Nat) : status f r d loss day = .firm n ↔ firm f r d loss day n := by
  unfold status firm
  cases evaluate f r d loss day <;> simp [inspectExact]

end Obligations.Audit.BookDischargeCuts
