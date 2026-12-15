import Audit.BookWarningCutsOrder
namespace Obligations.Audit.BookWarningCuts
open Surety BookWarning
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable {K P : Type} [DecidableEq K] [DecidableEq P]

open BookSubrogCuts BookSuretyCuts

structure File where
  debtorCash : Nat
  suretyCash : Nat
  credit : Nat
  notice : PaymentNotice
  log : List Transfer
  defence : DisclosedDefence
  main : Nat
  alternative : Nat
  original : Option Nat := none

variable (b : Bond K P) (key : K) (debtor creditor : P) (price day : Nat)
  (f : File)

def pair : ConsecutivePayments K P :=
  ⟨before b key debtor creditor price [],⟨day+1,f.debtorCash⟩,⟨day+1,f.suretyCash⟩,
    Nat.le_refl _,b.demand,.unsecuredFirst⟩

def dispute : Debt K P := ⟨key,debtor,creditor,price,{},b.demand⟩

local notation "T" => pair b key debtor creditor price day f
local notation "D" => dispute b key debtor creditor (f.original.getD price)
variable (out : PostedPayments K P)
local notation "Main" => primaryClaim out.file D day (day+1) [f.defence]
local notation "Alt" => transferredClaim out.file D day (day+1) [f.defence]

def clean :=
  b.ledger.all fun a => decide (a.day ≤ day ∧ (a.debt = key → a.part ≠ .principal))

def audit :=
  decide (out.creditedFromSurety = f.credit) &&
  refundOK T out f.notice (day+1) f.log &&
  value debtor b.terms.surety f.main Main &&
  value debtor b.terms.surety f.alternative Alt

def check :=
  clean b key day &&
  match (T).post with
  | .error _ => false
  | .ok result => audit b key debtor creditor price day f result

def resolved :=
  out.creditedFromSurety = f.credit ∧ settled T out f.notice (day+1) f.log ∧
  Main = .ok (Money.paymentDuty debtor b.terms.surety id f.main) ∧
  Alt = .ok (Money.paymentDuty debtor b.terms.surety id f.alternative) ∧
  (f.main ≠ f.alternative ↔ relevant day (day+1) f.defence ∧ fork f.defence.communication ∧
    transferredClaim out.file D day (day+1) [] ≠ Alt)

def justified :=
  (∀ a ∈ b.ledger, a.day ≤ day ∧ (a.debt = key → a.part ≠ .principal)) ∧
  ∃ result, (T).post = .ok result ∧ resolved b key debtor creditor price day f result

theorem same (a z : Nat) :
    Money.paymentDuty debtor creditor id a = Money.paymentDuty debtor creditor id z ↔ a = z := by
  by_cases h : a = 0 <;> by_cases g : z = 0 <;> simp [Money.paymentDuty,h,g] <;> omega

theorem auditExact (post : (T).post = .ok out) :
    audit b key debtor creditor price day f out = true ↔ resolved b key debtor creditor price day f out := by
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq,refundExact _ _ _ _ _ post,valueExact]
  constructor
  · rintro ⟨⟨⟨e,s⟩,a⟩,z⟩
    refine ⟨e,s,a,z,?_⟩
    rw [← impact,a,z,ne_eq,ne_eq,Except.ok.injEq,same]
  rintro ⟨e,s,a,z,_⟩
  exact ⟨⟨⟨e,s⟩,a⟩,z⟩

theorem checkExact :
    check b key debtor creditor price day f = true ↔ justified b key debtor creditor price day f := by
  simp only [check,clean,justified,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  cases h : (T).post with
  | error _ => simp
  | ok u => simp [auditExact _ _ _ _ _ _ _ u h]

end Obligations.Audit.BookWarningCuts
