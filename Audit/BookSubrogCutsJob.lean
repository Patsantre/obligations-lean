import Audit.BookSubrogCutsBridge
import Audit.BookYieldRegisterMissing
namespace Obligations.Audit.BookSubrogCuts
open Surety BookSubrogation
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {K P : Type} [DecidableEq K] [DecidableEq P]

open BookSuretyCuts Security RecipientPayment
variable (b : Bond K P) (key : K) (debtor creditor : P) (price : Nat)
  (c : BookPenaltyCuts.Case K) (rs : List AmountOnDay) (r : Report P) (y k p : Nat)
local notation "D" => c.day
local notation "L" => c.hearing.loss
local notation "F" => before b key debtor creditor price rs
local notation "Q" => RecoveryFile.unreimbursed F D

variable (i : Penalty.Incident K P) (fromPay toPay : Nat)

def window (r : Report P) (g q y a z : Nat) :=
  admissible r g q && decide (max a (low r g q) ≤ min z (high r g q y))

theorem windowExact (g q : Nat) :
    window r g q y fromPay toPay = true ↔
      ∃ p, fromPay ≤ p ∧ p ≤ toPay ∧ explains r g q y p := by
  simp only [window,Bool.and_eq_true,decide_eq_true_eq,exactPayment]
  constructor
  · rintro ⟨v,h⟩
    exact ⟨max fromPay (low r g q),by omega,by omega,v,by omega,by omega⟩
  rintro ⟨p,a,z,v,l,u⟩
  exact ⟨v,by omega⟩

def candidates (a z : Nat) := (List.range (z+1-a)).map (a+·)

theorem between (a z n : Nat) : n ∈ candidates a z ↔ a ≤ n ∧ n ≤ z := by
  rw [candidates,List.mem_map]
  simp only [BookYieldRegister.inRange]
  constructor
  · rintro ⟨x,h,rfl⟩
    omega
  intro h
  exact ⟨n-a,by omega,by omega⟩

def scan :=
  checkReturns F && ledgerOK b key D c &&
  (candidates (lower b key D c) (upper b key D c)).any (fun n =>
    decide (due b key debtor creditor D price L n = y) &&
    window r (remainder b key price c n) Q y fromPay toPay)

def joint :=
  timely F ∧ ∃ m k p,
    BookPenaltyCuts.exercise c key i m ∧ BookPenaltyCuts.explains c.selected.origin c.hearing k ∧
    reconciled b key D c k ∧ supported b key debtor creditor D price c k y ∧
    fromPay ≤ p ∧ p ≤ toPay ∧ explains r (remainder b key price c k) Q y p ∧
    recorded b key debtor creditor price c rs k p

theorem scanExact (v : BookGuarantor.formed b.terms)
    (s : b.terms.selects key debtor creditor = true)
    (h : BookPenaltyCuts.consistent c key i) :
    scan b key debtor creditor price c rs r y fromPay toPay = true ↔
    joint b key debtor creditor price c rs r y i fromPay toPay := by
  simp only [scan,Bool.and_eq_true,List.any_eq_true,between,
    decide_eq_true_eq,windowExact,← prefix_iff]
  constructor
  · rintro ⟨⟨t,g⟩,k,⟨l,u⟩,d,p,a,z,e⟩
    obtain ⟨w,f⟩ := (ledgerExact b key D c k).mpr ⟨g,l,u⟩
    obtain ⟨m,j,o⟩ := (BookPenaltyCuts.awardAt _ _ _ h k).mpr w
    exact ⟨t,m,k,p,j,o,f,(support b key debtor creditor D price c v k y).mpr d,a,z,e,
      recordExact b key debtor creditor price c rs r y k p v s t d e⟩
  rintro ⟨t,m,k,p,j,o,f,d,a,z,e,_⟩
  obtain ⟨g,l,u⟩ := (ledgerExact b key D c k).mp ⟨(BookPenaltyCuts.awardAt _ _ _ h k).mp ⟨m,j,o⟩,f⟩
  exact ⟨⟨t,g⟩,k,⟨l,u⟩,(support b key debtor creditor D price c v k y).mp d,p,a,z,e⟩

end Obligations.Audit.BookSubrogCuts
