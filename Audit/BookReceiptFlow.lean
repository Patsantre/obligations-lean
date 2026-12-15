import Audit.BookReceiptWait
namespace Obligations.Audit.BookReceipt
open Consistency Composition

open ProperRecipient RecipientPayment RecipientConsistency PaymentAllocation
variable {K P I : Type} {s : Sales K P I} {t : Tender s}

def total : List AmountOnDay → Nat
  | [] => 0
  | x :: xs => x.amount + total xs

def seen (day : Nat) : List AmountOnDay → Nat
  | [] => 0
  | x :: xs => (if x.day ≤ day then x.amount else 0) + seen day xs

theorem seen_bounds (xs : List AmountOnDay) {a b : Nat} (le : a ≤ b) :
    seen a xs ≤ seen b xs ∧ seen b xs ≤ total xs := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons x xs ih =>
    simp only [seen,total]
    split <;> split <;> omega

theorem whole (xs : List AmountOnDay) (day : Nat) :
    seen day xs = total xs ↔ ∀ x ∈ xs, 0 < x.amount → x.day ≤ day := by
  induction xs with
  | nil => simp [seen,total]
  | cons x xs ih =>
    have bound := (seen_bounds xs (Nat.le_refl day)).2
    simp only [seen,total,List.forall_mem_cons,← ih]
    split <;> omega

structure Route where
  cash : AmountOnDay
  authority : Authority
  receipts : List AmountOnDay
  capped : total receipts ≤ cash.amount
  order : ∀ x ∈ receipts, cash.day ≤ x.day

variable (r : Route) (day : Nat)

theorem unseen (early : day < r.cash.day) : seen day r.receipts = 0 := by
  have none : ∀ x ∈ r.receipts, day < x.day :=
    fun x mem => Nat.lt_of_lt_of_le early (r.order x mem)
  generalize r.receipts = xs at none ⊢
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at none
    simp [seen,ih none.2,Nat.not_le_of_lt none.1]

def snapshot (t : Tender s) : Handover t where
  cash := r.cash
  authority := r.authority
  reachedSeller :=
    if h : r.cash.day ≤ day then
      some ⟨⟨day,seen day r.receipts⟩,Nat.le_trans (seen_bounds _ (Nat.le_refl day)).2 r.capped,h⟩
    else none

variable [DecidableEq P]
def credit (t : Tender s) :=
  if t.recipient = s.seller ∨ r.authority.bindsCreditor = true then
    if r.cash.day ≤ day then r.cash.amount else 0
  else seen day r.receipts

theorem snapshot_exact (t : Tender s) :
    (snapshot r day t).credited day = credit r day t := by
  rw [credit_matches_receipt]
  by_cases h : r.cash.day ≤ day
  · simp [receivedAmount,snapshot,h,credit]
  · simp [receivedAmount,snapshot,h,credit,unseen r day (Nat.lt_of_not_ge h)]

theorem flow_bounds (t : Tender s) {a b : Nat} (le : a ≤ b) :
    credit r a t ≤ credit r b t ∧ credit r b t ≤ r.cash.amount := by
  unfold credit
  split
  · split <;> split <;> omega
  · have h := seen_bounds r.receipts le
    exact ⟨h.1,Nat.le_trans h.2 r.capped⟩

theorem full_credit (t : Tender s) (paid : r.cash.day ≤ day) :
    credit r day t = r.cash.amount ↔
      (t.recipient = s.seller ∨ r.authority.bindsCreditor = true) ∨
      (total r.receipts = r.cash.amount ∧ ∀ x ∈ r.receipts, 0 < x.amount → x.day ≤ day) := by
  rw [← whole]
  have bound := (seen_bounds r.receipts (Nat.le_refl day)).2
  have cap := r.capped
  unfold credit
  split <;> rename_i h <;> simp [h,paid] <;> omega

end Obligations.Audit.BookReceipt
