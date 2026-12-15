import Audit.BookGuarantorPair
namespace Obligations.Audit.BookGuarantor
open Surety
variable {K P : Type} [DecidableEq K] [DecidableEq P]

open BookFill BookFill.ChargeTests Consistency Composition
open BookCashBankTests (L over)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => priceBlock String
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)

structure Scenario where
  terms : Surety.Terms String String
  window : Window
  signature : Nat
  origin : Nat
  dueDate : Nat
  day : Nat
  request : String → DemandFacts
  previous : List (Receipt String)
  other : List (Entry String String)
  ask : Nat
  debtorPaid : Nat
  firstPaid : Nat
  secondPaid : Nat
  firstBurden : Nat
  toFirst : Nat
  toSecond : Nat

def debts (p : Security.Position String String) (s : Scenario) :=
  Entry.mk p.id p.debtor p.creditor s.origin s.dueDate p.due :: s.other

def openings (p : Security.Position String String) (s : Scenario)
    (i : Fin (debts p s).length) :=
  let row := (debts p s).get i
  if s.terms.covers .principal then s.terms.route.available (s.request row.id)
    (atDate s.terms s.window s.signature s.day row) else 0

def pairAt (face : Nat) (s : Scenario) : Shared 2 face :=
  let a := JointAccount.start (JointCoverage.whole (n := 2) (face := face))
  ((a.post (.debtor 0) s.debtorPaid).post (.surety 0) s.firstPaid).post (.surety 1) s.secondPaid

def supports (s : Scenario) :=
  let p := (y .backing).1.principal
  let a := pairAt p.due s
  s.terms.check = .ok () ∧ (debts p s).length = ((debts p s).map Entry.id).eraseDups.length ∧
  (∃ x, (∀ i, x i ≤ openings p s i) ∧ underCap s.terms s.day s.previous
      (PluralObligation.sumMembers (debts p s).length x) ∧
      PluralObligation.sumMembers (debts p s).length x = s.ask) ∧
  lePair a s.toFirst s.toSecond s.firstBurden

def accepted (s : Scenario) :=
  let p := BookAccessory.base
  let a := pairAt p.due s
  formed s.terms ∧ (debts p s).length = ((debts p s).map Entry.id).eraseDups.length ∧
  s.ask ≤ bounded s.terms s.day s.previous
    (PluralObligation.sumMembers (debts p s).length (openings p s)) ∧
  a.external.remaining = 0 ∧ s.firstBurden ≤ a.outlay 0 + a.outlay 1 ∧
  s.toFirst ≤ a.outlay 0 - s.firstBurden ∧ s.toSecond ≤ s.firstBurden - a.outlay 0

theorem scenario_iff (h : Block.solved T BookReadings.sarbash J (priceSource invoice true 50) y)
    (s : Scenario) : supports y s ↔ accepted s := by
  obtain ⟨i,u,v,b,d,_,_⟩ := price_balance (L over) invoice true 50 T BookReadings.sarbash invoice_link y h
  have a : (y .backing).1.principal.basis = .contract := (h .backing).1.2.2.2.2.2.1.1
  have eq : (y .backing).1.principal = BookAccessory.base := by
    generalize (y .backing).1.principal = p at i u v b d a ⊢
    cases p
    simp only [BookAccessory.base,Security.Position.mk.injEq]
    exact ⟨i,u,v,a,b,d⟩
  unfold supports
  rw [eq]
  simp only [accepted,form_iff,one_limit,both]

end Obligations.Audit.BookGuarantor
