import Audit.BookSubrogationRepaid
namespace Obligations.Audit.BookSubrogation
open Surety BookFill.Sales
variable {K P : Type} [DecidableEq K] [DecidableEq P]

open Security RecipientPayment
open BookFill BookFill.ChargeTests Consistency Composition
open BookCashBankTests (L over)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => priceBlock String
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)

structure Case where
  payment : Nat
  returns : List AmountOnDay
  day : Nat
  cash : Nat
  sale : Nat
  juniorPaid : Nat
  inherited : Nat
  used : Nat
  byHeir : Nat

def file (p : Position String String) (s : Case) : RecoveryFile String String where
  terms := {id := "П1", debtor := p.debtor, creditor := p.creditor, surety := "П", formation := .writtenAgreement, scope := .specified p.id, effectiveFrom := 0}
  loan := ⟨p.id,p.debtor,p.creditor,0,p.due,[⟨1,p.due⟩],by simp [List.foldl],[]⟩
  journal := [⟨p.id,2,.principal,s.payment,some "П1"⟩]
  returnedToSurety := s.returns

def pool (p : Position String String) (s : Case) : Balances :=
  ⟨p.due-s.payment, (file p s).unreimbursed s.day⟩

def heard (s : Case) :=
  let p := (y .backing).1.principal
  let b := pool p s
  (∀ r ∈ s.returns, r.day ≤ s.day) ∧ 2 ≤ s.day ∧ s.payment ≤ p.due ∧ timely (file p s) ∧
  (∃ es, offered es = s.cash ∧ sold es = s.sale ∧
    b.surety - (run b es).surety = s.juniorPaid) ∧
  (Heir.mk "наследник" s.inherited s.used).available (b.surety-s.juniorPaid) = s.byHeir

def consistent (s : Case) :=
  let b := pool BookAccessory.base s
  (∀ r ∈ s.returns, r.day ≤ s.day) ∧ 2 ≤ s.day ∧ s.payment ≤ 290 ∧ checkReturns (file BookAccessory.base s) = true ∧
  (junior b s.sale 0 ≤ s.juniorPaid ∧ s.juniorPaid ≤ junior b s.sale s.cash) ∧
  min (b.surety-s.juniorPaid) (s.inherited-s.used) = s.byHeir

theorem case_iff (h : Block.solved T BookReadings.sarbash J (priceSource invoice true 50) y)
    (s : Case) : heard y s ↔ consistent s := by
  obtain ⟨i,u,v,b,d,_,_⟩ := price_balance (L over) invoice true 50 T BookReadings.sarbash invoice_link y h
  have a : (y .backing).1.principal.basis = .contract := (h .backing).1.2.2.2.2.2.1.1
  have eq : (y .backing).1.principal = BookAccessory.base := by
    generalize (y .backing).1.principal = p at i u v b d a ⊢
    cases p
    simp only [BookAccessory.base,Position.mk.injEq]
    exact ⟨i,u,v,a,b,d⟩
  unfold heard
  rw [eq]
  simp only [consistent,prefix_iff,all_orders,Heir.available]
  rfl

end Obligations.Audit.BookSubrogation
