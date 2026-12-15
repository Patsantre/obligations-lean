import Audit.BookClaimPrecision
import Audit.BookSecurityGapsCore
import Audit.BookFilingDeadline
import Audit.BookRecourseTests
import Audit.BookBeneficiaryTests
namespace Obligations.Audit.BookClaimSecurity
open IndependentGuarantee GuaranteeResponse
open BookBank
open BookUnified (ledger105)
open BookCashBankTests (snd2 fst2 rates award2 check2)
open BookFill BookReadings BookDoubt
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {K P : Type}
def grounds (s : Suspension K) :=
  Variation.byTime s.act.start s.act.start = true ∧ s.act.start.before s.actualEnd = true ∧
  s.act.start.before s.act.cap = true ∧ s.grounds = .justified ∧
    ((s.withinReview = true ∧ s.act.cap.before s.statedEnd = false) ∨
       s.act.disputedEffect = some true)

theorem endRule (r : Examination.Report K P) (s : Suspension K)
    (claim : Obligation P (Transfer K)) (ok : grounds s)
    (begun : r.asOf.before s.act.start = false)
    (ended : r.asOf.before s.actualEnd = false ∨ r.asOf.before s.act.cap = false)
    (due : r.outstanding = some claim) :
    (disposition r (some s) = .payAfterHold claim ↔ r.refusalReasons = []) ∧
    (∀ xs, disposition r (some s) = .refuse xs ↔ r.refusalReasons = xs ∧ xs ≠ []) := by
  have lawful := (BookPause.justified s s.act.start).mpr ok
  have reject := BookPause.refusal r (some s)
  refine ⟨⟨?_,?_⟩,reject⟩
  · intro paid
    apply Classical.byContradiction
    intro bad
    have fail := (reject _).mpr ⟨rfl,bad⟩
    rw [paid] at fail
    contradiction
  intro clear
  rcases ended with early|cap
  · simp [disposition,clear,due,Id.run,List.isEmpty,begun,Suspension.inForce,early,ok.2.1,lawful]
  exact BookSecurityGaps.afterHold r s claim clear due begun cap ok.2.1 lawful

def price (a n : Nat) := (netExposure a 0 0 n).onDemand
def row (a n p c : Nat) : BookRecourse.Line := ⟨p,price a n,c,0⟩
def recovery (a n p c : Nat) := BookRecourse.covered .full 0 (row a n p c)

theorem accounts (a n p c : Nat) :
    price a n ≤ a ∧ price a n ≤ n ∧
    recovery a n p c = min p (max (price a n) c) ∧
    recovery a n p c = min p (price a n) + (min p c - min p (price a n)) ∧
    p - recovery a n p c + recovery a n p c = p ∧
    (recovery a n p c > price a n ↔ price a n < p ∧ price a n < c) := by
  have bound := exposureBounds a 0 0 n
  have eq : recovery a n p c = min p (max (price a n) c) := BookRecourse.consent _
  have parts := BookRecourse.formula .full 0 (row a n p c)
  change recovery a n p c = _ at parts
  simp only [BookRecourse.base,BookRecourse.floor,row,Cover.Share.amount,Nat.zero_min,Nat.max_zero] at parts
  exact ⟨bound.1,bound.2,eq,parts,by omega,by omega⟩

local notation "L" => ledger105
local notation "S" => snd2.suspension.get (by rfl)
local notation "G" => guarantee String
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "Old" => guaranteeSource L "кандидат" snd2.review S
abbrev Bank := BookPointBank.Result

def source (y : Bank) := (G).solved T sarbash revised y

def agrees (y : Bank) :=
  BookPointLinks.bankFacts y ∧
  (BookBank.terms L).presentation.withinDeadline (deadline L) (sent L) = true ∧
  (y .packet).2 = review L ∧
  y .release = some (issue L) ∧
  (y .assign ≠ .ok .transferred) ∧
  y .cover = (BookBank.parts L,borne L) ∧
  disposition fst2.review fst2.suspension = .suspended (bankRight L) (resume L) ∧
  y .hold = disposition snd2.review (some S) ∧
  (∀ xs, y .hold = .refuse xs ↔ snd2.review.refusalReasons = xs ∧ xs ≠ []) ∧
  charged L ≤ ledger105.contract.ceiling ∧ charged L ≤ ledger105.contract.requested ∧
  reimburse L = min ledger105.contract.paid (max (charged L) ledger105.contract.consent) ∧
  reimburse L = credit L + (min ledger105.contract.paid ledger105.contract.consent - credit L) ∧
  (y .cover).2 + reimburse L = ledger105.contract.paid

theorem extract (y : Bank) (h : source y) : agrees y := by
  obtain ⟨valid,k,blocked,w⟩ := guarantee_read L "кандидат" rates award2 snd2.review
    S T sarbash check2 rfl rfl
  have eq := Block.unique T sarbash G Old valid y _ ((preserved y).mpr h) w
  have gate : grounds S := ⟨rfl,rfl,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  have pay := endRule snd2.review S (bankRight L) gate rfl (.inl rfl) rfl
  have amounts := accounts 400 500 450 420
  refine ⟨BookPointLinks.inFile y h,(BookFiling.timely ..).mpr (.inl (by decide)),?_⟩
  rw [eq]
  refine ⟨rfl,rfl,blocked,rfl,?_,(pay.1.mpr rfl).symm,?_,
     amounts.1,amounts.2.1,amounts.2.2.1,amounts.2.2.2.1,amounts.2.2.2.2.1⟩
  · apply (BookPause.paused fst2.review S (bankRight L) (resume L) rfl rfl).mpr
    exact ⟨(BookPause.justified S _).mpr gate,rfl⟩
  intro xs
  rw [←pay.2 xs,pay.1.mpr rfl]
  exact Iff.rfl

end Obligations.Audit.BookClaimSecurity
