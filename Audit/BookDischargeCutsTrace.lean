import Audit.BookDischargeCutsFile
namespace Obligations.Audit.BookDischargeCuts
open Surety Surety.Change Surety.Lifecycle Surety.Deadline
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable {K P : Type} [DecidableEq K] [DecidableEq P]

variable (f : Facts K P) (r : RecoveryFile K P) (d : DemandFacts) (loss : Impairment)

def amountAt (day balance : Nat) :=
  match evaluate f r d loss day with
  | .error _ => none
  | .ok o =>
    if BookWarningCuts.value r.loan.debtor r.loan.creditor balance (.ok o.onDebtor) then
      match inspect r o with
      | .firm n => some n
      | _ => none
    else none

def justified (day balance n : Nat) :=
  ∃ o, evaluate f r d loss day = .ok o ∧ o.onDebtor = Money.paymentDuty r.loan.debtor r.loan.creditor id balance ∧
    o.standing = .continues ∧ o.unresolved = 0 ∧
    o.onSurety = Money.paymentDuty r.terms.surety r.loan.creditor id n

theorem amountExact (day balance n : Nat) :
    amountAt f r d loss day balance = some n ↔ justified f r d loss day balance n := by
  unfold amountAt justified
  cases evaluate f r d loss day with
  | error _ => simp
  | ok o =>
    simp only [Except.ok.injEq,exists_eq_left,← inspectExact]
    have h := BookWarningCuts.valueExact r.loan.debtor r.loan.creditor balance (.ok o.onDebtor)
    simp only [Except.ok.injEq] at h
    split
    next a => cases j : inspect r o <;> simp [h.mp a,j]
    next a => simp [mt h.mpr a]

variable (p : ConsecutivePayments K P) (out : PostedPayments K P)
  (day price demand : Nat)
local notation "B" => p.opening
local notation "A" => BookChronology.first p
local notation "Pay" => p.suretyPayment.day
local notation "Left" => price - p.debtorPayment.amount
local notation "Cash" => p.suretyPayment.amount

def trace :=
  amountAt f B p.demand loss day price = some demand ∧
  ∃ a b, amountAt f B p.demand loss Pay price = some a ∧
    amountAt f A p.demand loss Pay Left = some b ∧
    splitPayment Cash a b = out.toPaymentSplit ∧
    amountAt f out.file p.demand loss Pay (Left-out.creditedFromSurety) = some 0

def verify :=
  match amountAt f B p.demand loss day price, amountAt f B p.demand loss Pay price,
      amountAt f A p.demand loss Pay Left,
      amountAt f out.file p.demand loss Pay (Left-out.creditedFromSurety) with
  | some n, some a, some b, some z =>
      decide (n = demand ∧ matchesSplit Cash a b out.toPaymentSplit ∧ z = 0)
  | _,_,_,_ => false

theorem verifyExact (pos : 0 < out.repeated) :
    verify f loss p out day price demand = true ↔ trace f loss p out day price demand := by
  unfold verify trace
  cases amountAt f B p.demand loss day price <;>
    cases amountAt f B p.demand loss Pay price <;>
    cases amountAt f A p.demand loss Pay Left <;>
    cases amountAt f out.file p.demand loss Pay (Left-out.creditedFromSurety) <;>
    simp [identify _ _ _ _ pos,and_assoc]

theorem exactAfter (pos : 0 < out.repeated) (run : p.post = .ok out)
    (h : trace f loss p out day price demand) :
    justified f B p.demand loss day price demand ∧
    justified f A p.demand loss Pay Left out.creditedFromSurety ∧
    ∃ a b, justified f B p.demand loss Pay price a ∧ BookChronology.due p B = .ok b ∧
      min Cash a = min Cash b := by
  obtain ⟨j,a,b,u,v,w,_⟩ := h
  have e := (identify _ _ _ _ pos).mp w
  obtain ⟨_,x,z,t,_,eq⟩ := BookChronology.posted _ _ run
  have k : splitPayment Cash x z = out.toPaymentSplit := congrArg PostedPayments.toPaymentSplit eq.symm
  have l := (uniqueAfter _ _ _ _ pos k a b).mp w
  have same : out.creditedFromSurety = b := e.2.1
  rw [same]
  exact ⟨(amountExact ..).mp j,(amountExact ..).mp v,a,x,(amountExact ..).mp u,t,l.2⟩

end Obligations.Audit.BookDischargeCuts
