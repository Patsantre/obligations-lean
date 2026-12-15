import Audit.BookSubrogCutsRecord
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

def remainder := gross price (k - posted b key D .penalty) (L-k-posted b key D .damages)
def principalPart := if b.terms.covers .principal then price else 0
def penaltyPart := if b.terms.covers .penalty then k - posted b key D .penalty else 0
def damagesPart := if b.terms.covers .damages then L-k-posted b key D .damages else 0

local notation "G" => remainder b key price c k
local notation "X" => principalPart b price
local notation "Y" => penaltyPart b key c k
local notation "Z" => damagesPart b key c k
local notation "U" => updated b key debtor creditor D price rs X Y p

theorem covered : due b key debtor creditor D price L k ≤ gross X Y Z := by
  change due _ _ _ _ _ _ _ _ ≤ subtotal b key D price L k
  unfold due netDebt exposure BookGuarantor.bounded available
  cases b.terms.remainingLimit D b.ledger <;> simp only [Option.elim] <;> split <;> omega

def recorded :=
  (min X p + min Y (p-X) + (p-X-Y) = p ∧ p-X-Y ≤ Z) ∧
  timely U ∧ (U).unreimbursed D = Q + p ∧
  transfer U D ((F).paid D + p) (Q + p) ∧
  ∀ h : Hearing K P,
    b.terms.amount D [invoice b key debtor creditor price L k] b.ledger (some (key,b.loss))
      (some {h with contractualBan := true, debtorPosition := .admittedDebt}) =
    b.terms.amount D [invoice b key debtor creditor price L k] b.ledger (some (key,b.loss))
      (some {h with contractualBan := false, debtorPosition := .waivedObjections})

theorem recordExact (valid : BookGuarantor.formed b.terms)
    (sel : b.terms.selects key debtor creditor = true) (ok : timely F)
    (amount : due b key debtor creditor D price L k = y)
    (e : explains r G Q y p) : recorded b key debtor creditor price c rs k p := by
  have h := (defenceExact r y p).mp e.2.1
  have a : p ≤ gross X Y Z := by
    have z := covered b key debtor creditor price c k
    rw [amount] at z
    exact Nat.le_trans h (Nat.le_trans (Nat.min_le_left ..) z)
  obtain ⟨t,v⟩ := principal b key debtor creditor D price rs X Y p ok
  refine ⟨splitPayment _ _ _ _ a,t,v,?_,fun h => survives h _ _ _ _ _⟩
  have u := transferExact U D ((BookGuarantor.form_iff _).mpr valid) sel
  rw [paidMore,if_pos (Nat.le_refl _),v] at u
  exact u

end Obligations.Audit.BookSubrogCuts
