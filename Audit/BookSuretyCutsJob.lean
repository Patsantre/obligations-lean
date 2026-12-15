import Audit.BookSuretyCutsRange
namespace Obligations.Audit.BookSuretyCuts
open Surety BookGuarantor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {K P : Type} [DecidableEq K] [DecidableEq P]

open BookPenaltyCuts
variable (b : Bond K P) (key : K) (debtor creditor : P) (day price : Nat) (c : Case K)
local notation "R" => posted b key day Component.penalty
local notation "D" => posted b key day Component.damages
local notation "L" => c.hearing.loss
local notation "O" => c.selected.origin
local notation "H" => c.hearing

def reconciled (k : Nat) := R ≤ k ∧ D ≤ L - k ∧
  ∀ w ∈ c.hearing.reports, w.paid ≤ R + D

def lower := max (bottom O H) R
def upper := if D = 0 then top O H else min (top O H) (L-D)
def ledgerOK := decide (D ≤ L) && c.hearing.reports.all fun w => decide (w.paid ≤ R + D)

local notation "Lo" => lower b key day c
local notation "Hi" => upper b key day c
local notation "F" => due b key debtor creditor day price L
local notation "X" => exposure b key debtor creditor day price L

theorem ledgerExact (k : Nat) :
    (bottom O H ≤ k ∧ k ≤ top O H) ∧ reconciled b key day c k ↔
    ledgerOK b key day c = true ∧ Lo ≤ k ∧ k ≤ Hi := by
  simp only [reconciled,ledgerOK,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,lower,upper]
  constructor
  · rintro ⟨⟨l,u⟩,p,d,w⟩
    refine ⟨⟨by omega,w⟩,by omega,?_⟩
    split <;> omega
  rintro ⟨⟨a,w⟩,l,u⟩
  split at u <;> exact ⟨⟨by omega,by omega⟩,by omega,by omega,w⟩

def supported (k y : Nat) :=
  b.terms.amount day [invoice b key debtor creditor price L k] b.ledger (some (key,b.loss)) = .ok y ∧
  (y < X k ↔ protectedLoss b.loss b.terms.citizen ∧
    net b.loss.current < X k ∧ net b.loss.current < net b.loss.original) ∧
  underCap b.terms day b.ledger y

theorem support (valid : formed b.terms) (k y : Nat) :
    supported b key debtor creditor day price c k y ↔ F k = y := by
  rw [supported,amount _ _ _ _ _ _ _ _ valid,Except.ok.injEq]
  refine ⟨And.left,?_⟩
  rintro rfl
  refine ⟨rfl,?_,?_⟩
  · rw [← positive]
    have h := releaseWithinExposure b.loss b.terms.citizen (X k)
    unfold due netDebt
    omega
  intro limit eq
  exact withinAgreedLimit b.terms day limit _ _ _ _ eq (amount b key debtor creditor day price L k valid)

def recognized := match b.terms.check with
  | .ok _ => true
  | .error _ => false

theorem recognizedExact : recognized b = true ↔ formed b.terms := by
  rw [← form_iff,recognized]
  cases b.terms.check <;> simp

def accepts (y : Nat) :=
  recognized b && ledgerOK b key day c && decide (Lo ≤ Hi) &&
    decide (F (pivot b key day Lo Hi) ≤ y ∧ y ≤ max (F Lo) (F Hi))

variable (i : Penalty.Incident K P)

def possible (y : Nat) := formed b.terms ∧
  ∃ m k, exercise c key i m ∧ explains O H k ∧ reconciled b key day c k ∧
    supported b key debtor creditor day price c k y

theorem decision (h : consistent c key i) (y : Nat) :
    accepts b key debtor creditor day price c y = true ↔ possible b key debtor creditor day price c i y := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,recognizedExact]
  constructor
  · rintro ⟨⟨⟨v,g⟩,u⟩,z⟩
    obtain ⟨k,l,r,e⟩ := (image b key debtor creditor day price L Lo Hi u y).mpr z
    obtain ⟨a,d⟩ := (ledgerExact b key day c k).mpr ⟨g,l,r⟩
    obtain ⟨m,x,w⟩ := (awardAt _ _ _ h k).mpr a
    exact ⟨v,m,k,x,w,d,(support _ _ _ _ _ _ _ v k y).mpr e⟩
  rintro ⟨v,m,k,x,w,d,z⟩
  obtain ⟨g,l,r⟩ := (ledgerExact b key day c k).mp ⟨(awardAt _ _ _ h k).mp ⟨m,x,w⟩,d⟩
  have u := Nat.le_trans l r
  exact ⟨⟨⟨v,g⟩,u⟩,(image b key debtor creditor day price L Lo Hi u y).mp
    ⟨k,l,r,(support _ _ _ _ _ _ _ v k y).mp z⟩⟩

end Obligations.Audit.BookSuretyCuts
