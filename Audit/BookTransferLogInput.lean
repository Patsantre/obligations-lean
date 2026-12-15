import Audit.BookTransferLogSum
namespace Obligations.Audit.BookTransferLog
open BookBeneficiary
open BookExpenseLink (recourse evidence)
open BookUnified (burden contribution ledger105)
open BookBankGap (actual)
open BookAuthorArchive (Journal Queries asks)
open BookCoercion (Reading)
open IndependentGuarantee.BeneficiaryLiability (Causation)
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000
open Surety (Moment)
open BookRecoup (Credit)
open IndependentGuarantee.Variation (Reimbursement)
open IndependentGuarantee.BeneficiaryLiability (Restoration)

def through (a b : Moment) := b.before a = false
instance (a b : Moment) : Decidable (through a b) := by unfold through; infer_instance

theorem self (a : Moment) : through a a := by simp [through,Moment.before]

theorem trans {a b c : Moment} (ab : through a b) (bc : through b c) : through a c := by
  simp [through,Moment.before] at *
  omega

theorem flip {a b : Moment} (ab : ¬ through a b) : through b a := by
  simp [through,Moment.before] at *
  omega

abbrev Row := String × (Reimbursement String ⊕ Restoration String)

def stamp : Row → Moment
  | (_, .inl r) => r.atTime
  | (_, .inr r) => r.atTime

def amount : Row → Nat
  | (_, .inl r) => r.amount
  | (_, .inr r) => r.amount

def eligible (r : Row) : Bool :=
  decide (amount r = 0) || (decide (through (BookBank.paidAt ledger105) (stamp r)) &&
  match r.2 with
  | .inl a => decide (a.payer = .principal ∧ a.demand = some "т")
  | .inr a =>
    match a.victim,a.head with
    | _,.capital => true
    | .principal,.expense name => decide (name = "кредит" ∧ through ⟨15,1⟩ a.atTime)
    | _,_ => false)

def internal (r : Row) : Bool :=
  match r.2 with
  | .inl _ => true
  | .inr _ => false

def visible (r : Row) := decide (through (stamp r) actual.cut ∧ (internal r = true ∨ 0 < amount r))

def admitted (xs : List Row) :=
  ∀ a ∈ xs, visible a = true → eligible a = true ∧
    ∀ b ∈ xs, visible b = true → a.1 = b.1 → (internal a = internal b ∨ (0 < amount a ∧ 0 < amount b)) → a = b

def inspect (xs : List Row) :=
  xs.all fun a => !visible a || (eligible a &&
    xs.all fun b => !visible b || decide (a.1 = b.1 → (internal a = internal b ∨ (0 < amount a ∧ 0 < amount b)) → a = b))

theorem inspect_iff (xs : List Row) : inspect xs = true ↔ admitted xs := by
  simp only [inspect,admitted,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true,decide_eq_true_iff]
  have rule (b : Bool) (p : Prop) : ((!b) = true ∨ p) ↔ (b = true → p) := by cases b <;> simp
  simp only [rule]

def credit : Row → Credit
  | (_, .inl a) => ⟨a.amount,0,0,0⟩
  | (_, .inr a) =>
    match a.victim,a.head with
    | .guarantor,.capital => ⟨0,a.amount,0,0⟩
    | .principal,.capital => ⟨0,0,a.amount,0⟩
    | .principal,.expense _ => ⟨0,0,0,a.amount⟩
    | _,_ => BookRecoup.start

def weight (t : Moment) (k : Credit → Nat) (r : Row) :=
  if visible r = true ∧ through (stamp r) t then k (credit r) else 0

def state (xs : List Row) (t : Moment) : Credit :=
  ⟨total (weight t Credit.reimbursed) xs,total (weight t Credit.bank) xs,
    total (weight t Credit.principal) xs,total (weight t Credit.expense) xs⟩

end Obligations.Audit.BookTransferLog
