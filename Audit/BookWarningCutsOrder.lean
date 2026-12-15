import Audit.BookWarningCutsRefund
namespace Obligations.Audit.BookWarningCuts
open Surety BookWarning
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable {K P : Type} [DecidableEq K] [DecidableEq P]

open BookSubrogCuts BookSubrogation
variable (r : Report P) (g q y p firstPaid : Nat)
local notation "B" => balances g q p

def ordered :=
  firstPaid ≤ r.offeredCash ∧ ∃ es,
    offered es = r.offeredCash-firstPaid ∧ sold es = r.soldFor ∧
    (B).surety - (run B (.cash firstPaid :: es)).surety = r.toSurety

theorem orderExact : ordered r g q p firstPaid ↔
    firstPaid ≤ r.offeredCash ∧ proceeds r g q p ∧
    junior B r.soldFor firstPaid ≤ r.toSurety := by
  have e : ordered r g q p firstPaid ↔ firstPaid ≤ r.offeredCash ∧
      junior (pay B firstPaid) r.soldFor 0 ≤ r.toSurety ∧
      r.toSurety ≤ junior (pay B firstPaid) r.soldFor (r.offeredCash-firstPaid) := by
    rw [ordered,← all_orders]
    rfl
  rw [e,proceeds,all_orders]
  simp only [payout,pay]
  omega

def fits := window r g q y p p &&
  decide (firstPaid ≤ r.offeredCash ∧ junior B r.soldFor firstPaid ≤ r.toSurety)

theorem fitsExact : fits r g q y p firstPaid = true ↔
    BookSubrogCuts.explains r g q y p ∧ ordered r g q p firstPaid := by
  rw [fits,Bool.and_eq_true,windowExact,decide_eq_true_eq,orderExact]
  constructor
  · rintro ⟨⟨x,a,b,h⟩,u,w⟩
    have t := Nat.le_antisymm a b
    subst x
    exact ⟨h,u,h.2.2.1,w⟩
  rintro ⟨h,u,_,w⟩
  exact ⟨⟨p,Nat.le_refl _,Nat.le_refl _,h⟩,u,w⟩

open BookSuretyCuts Security RecipientPayment
variable (b : Bond K P) (key : K) (debtor creditor : P) (price : Nat)
  (c : BookPenaltyCuts.Case K)
local notation "D" => c.day
local notation "L" => c.hearing.loss
local notation "F" => before b key debtor creditor price []
local notation "Q" => RecoveryFile.unreimbursed F D

variable (i : Penalty.Incident K P)

def inspectOrder :=
  ledgerOK b key D c &&
  (candidates (lower b key D c) (upper b key D c)).any (fun n =>
    decide (due b key debtor creditor D price L n = y) &&
    fits r (remainder b key price c n) Q y p firstPaid)

def proofOrder :=
  ∃ m k,
    BookPenaltyCuts.exercise c key i m ∧ BookPenaltyCuts.explains c.selected.origin c.hearing k ∧
    reconciled b key D c k ∧ supported b key debtor creditor D price c k y ∧
    BookSubrogCuts.explains r (remainder b key price c k) Q y p ∧
    recorded b key debtor creditor price c [] k p ∧
    ordered r (remainder b key price c k) Q p firstPaid

theorem inspectExact (v : BookGuarantor.formed b.terms)
    (s : b.terms.selects key debtor creditor = true)
    (h : BookPenaltyCuts.consistent c key i) :
    inspectOrder r y p firstPaid b key debtor creditor price c = true ↔
    proofOrder r y p firstPaid b key debtor creditor price c i := by
  simp only [inspectOrder,Bool.and_eq_true,List.any_eq_true,between,decide_eq_true_eq,fitsExact]
  constructor
  · rintro ⟨u,k,⟨l,z⟩,d,t,a⟩
    obtain ⟨w,f⟩ := (ledgerExact b key D c k).mpr ⟨u,l,z⟩
    obtain ⟨m,j,o⟩ := (BookPenaltyCuts.awardAt _ _ _ h k).mpr w
    have time : timely F := (prefix_iff _).mpr rfl
    exact ⟨m,k,j,o,f,(support b key debtor creditor D price c v k y).mpr d,t,
      recordExact b key debtor creditor price c [] r y k p v s time d t,a⟩
  rintro ⟨m,k,j,o,f,d,t,_,a⟩
  obtain ⟨u,l,z⟩ := (ledgerExact b key D c k).mp ⟨(BookPenaltyCuts.awardAt _ _ _ h k).mp ⟨m,j,o⟩,f⟩
  exact ⟨u,k,⟨l,z⟩,(support b key debtor creditor D price c v k y).mp d,t,a⟩

theorem forget (h : proofOrder r y p firstPaid b key debtor creditor price c i) :
    joint b key debtor creditor price c [] r y i p p := by
  obtain ⟨m,k,j,o,f,d,t,a,_⟩ := h
  exact ⟨(prefix_iff _).mpr rfl,m,k,p,j,o,f,d,Nat.le_refl _,Nat.le_refl _,t,a⟩

end Obligations.Audit.BookWarningCuts
