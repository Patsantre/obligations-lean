import Audit.BookReceiptFlow
namespace Obligations.Audit.BookReceipt
open Consistency Composition

open ProperRecipient RecipientPayment RecipientConsistency PaymentAllocation
variable {K P I : Type} {s : Sales K P I} {t : Tender s}

/-- Реконструкция без дополнительного условия о предъявлении.
На с. 50 отдельно не разобран случай отсутствия предъявления. -/
def protectedByText : Authority → Bool
  | .authorized | .formerPower _ .neitherKnewNorShouldHaveKnown => true
  | _ => false

def broad (r : Route) : Route :=
  {r with authority := if protectedByText r.authority then .authorized else .unauthorized}

variable [DecidableEq P] (r : Route) (day : Nat) (t : Tender s)

theorem divergence :
    credit (broad r) day t ≠ credit r day t ↔
      t.recipient ≠ s.seller ∧
      r.authority = .formerPower false .neitherKnewNorShouldHaveKnown ∧
      r.cash.day ≤ day ∧ seen day r.receipts < r.cash.amount := by
  have bound := Nat.le_trans (seen_bounds r.receipts (Nat.le_refl day)).2 r.capped
  by_cases time : r.cash.day ≤ day
  · by_cases who : t.recipient = s.seller <;> cases a : r.authority with
    | formerPower b k =>
      cases b <;> cases k <;>
        simp [broad,credit,who,time,protectedByText,a,Authority.bindsCreditor] <;> omega
    | _ => simp [broad,credit,who,time,protectedByText,a,Authority.bindsCreditor]
  simp [broad,credit,time,unseen r day (Nat.lt_of_not_ge time)]

def fromHandover (h : Handover t) : Route :=
  ⟨h.cash,h.authority,(h.reachedSeller.map Onward.toAmountOnDay).toList,
    by cases h.reachedSeller with
       | none => exact Nat.zero_le _
       | some x => simpa [total] using x.withinPayment,
    by cases h.reachedSeller with
       | none => simp
       | some x => simpa using x.afterHandover⟩

theorem single (h : Handover t) :
    credit (fromHandover t h) day t = h.credited day := by
  rw [credit_matches_receipt]
  cases e : h.reachedSeller <;> simp [credit,fromHandover,receivedAmount,e,seen]

theorem no_extra (h : Handover t) (proper : t.recipient = s.seller ∨
    h.authority.bindsCreditor = true) (paid : h.cash.day ≤ day) :
    credit (broad (fromHandover t h)) day t = h.cash.amount := by
  have agree : ¬ credit (broad (fromHandover t h)) day t ≠ credit (fromHandover t h) day t := by
    rw [divergence]
    rintro ⟨stranger,former,_⟩
    change h.authority = _ at former
    have ok := proper.resolve_left stranger
    rw [former] at ok
    contradiction
  rw [Classical.not_not.mp agree,single,receiptThroughAuthorized h proper day paid]

def report : Option Nat :=
  if credit (broad r) day t = credit r day t then some (credit r day t) else none

theorem gap_iff :
    report r day t = none ↔
      t.recipient ≠ s.seller ∧
      r.authority = .formerPower false .neitherKnewNorShouldHaveKnown ∧
      r.cash.day ≤ day ∧ seen day r.receipts < r.cash.amount := by
  rw [← divergence]
  simp [report]

theorem actual_receipt (paid : r.cash.day ≤ day) :
    report r day t = some r.cash.amount ↔
      (t.recipient = s.seller ∨ r.authority.bindsCreditor = true) ∨
      (total r.receipts = r.cash.amount ∧ ∀ x ∈ r.receipts, 0 < x.amount → x.day ≤ day) := by
  rw [← full_credit r day t paid]
  unfold report
  split
  · simp
  rename_i h
  obtain ⟨stranger,a,_,lt⟩ := (divergence r day t).mp h
  simp [credit,stranger,a,Authority.bindsCreditor,Nat.ne_of_lt lt]

end Obligations.Audit.BookReceipt
