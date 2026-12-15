import Audit.BookSubrogCutsComplete
import Audit.BookWarningTests
namespace Obligations.Audit.BookWarningCuts
open Surety BookWarning
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false
variable {K P : Type} [DecidableEq K] [DecidableEq P]

variable (f : RecoveryFile K P) (d : Debt K P) (review asOf : Nat) (e : DisclosedDefence)
local notation "N" => e.communication
local notation "Raw" => transferredClaim f d review asOf
local notation "Main" => primaryClaim f d review asOf

theorem erase (date : (N).lastOpportunity = review) (known : (N).objectionKnownFrom ≤ asOf)
    (barred : (N).status = .cannotRaiseAgainstSurety) :
    Raw [e] = Raw [] := by
  simp only [transferredClaim,List.forIn_cons,List.forIn_nil,date,known,barred,
    bne_self_eq_false,Bool.false_eq_true,if_false,if_true,bind,Except.bind,pure,Except.pure]

theorem direction (n : ObjectionNotice) (h : fork n) :
    primary n = .cannotRaiseAgainstSurety ∧ n.status = .preserved := by
  obtain ⟨a,b,c,w,r,s,t⟩ := h
  unfold missing at r s
  simp [primary,missing,ObjectionNotice.status,a,b,c,Nat.not_lt.mpr w,r,s,t]

def relevant := (N).lastOpportunity = review ∧ (N).objectionKnownFrom ≤ asOf

theorem impact :
    Main [e] ≠ Raw [e] ↔ relevant review asOf e ∧ fork N ∧ Raw [] ≠ Raw [e] := by
  have key : Main [e] = if (N).lastOpportunity = review ∧ (N).objectionKnownFrom ≤ asOf ∧
      primary N = .cannotRaiseAgainstSurety then Raw [] else Raw [e] := by
    by_cases a : (N).lastOpportunity = review <;> by_cases b : (N).objectionKnownFrom ≤ asOf <;>
      by_cases c : primary N = .cannotRaiseAgainstSurety <;>
      simp [primaryClaim,primaryEntries,a,b,c]
  rw [key]
  split
  next h =>
    obtain ⟨a,b,c⟩ := h
    refine ⟨fun u => ⟨⟨a,b⟩,(difference N).mp ?_,u⟩,fun w => w.2.2⟩
    intro eq
    exact u (erase f d review asOf e a b (eq.symm.trans c)).symm
  next h =>
    refine ⟨fun no => False.elim (no rfl),?_⟩
    rintro ⟨⟨a,b⟩,w,_⟩
    exact False.elim (h ⟨a,b,(direction N w).1⟩)

def value (debtor creditor : P) (n : Nat) (answer : Except NoticeIssue (Option (Obligation P Nat))) :=
  match answer, Money.paymentDuty debtor creditor id n with
  | .ok none, none => true
  | .ok (some ⟨a,b,.perform v⟩), some ⟨x,y,.perform u⟩ => decide (a=x ∧ b=y ∧ v=u)
  | _,_ => false

theorem valueExact (debtor creditor : P) (n : Nat) (a : Except NoticeIssue (Option (Obligation P Nat))) :
    value debtor creditor n a = true ↔ a = .ok (Money.paymentDuty debtor creditor id n) := by
  cases a with
  | error _ => simp [value]
  | ok w =>
    cases w with
    | none => by_cases h : n = 0 <;> simp [value,Money.paymentDuty,h]
    | some z =>
      rcases z with ⟨x,y,c⟩
      cases c <;> by_cases h : n = 0 <;> simp [value,Money.paymentDuty,h,and_assoc]

end Obligations.Audit.BookWarningCuts
