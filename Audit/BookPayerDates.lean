import Audit.BookPayerShares
import Audit.BookReceiptTests
namespace Obligations.Audit.BookPayer
open Consistency Composition

open RecipientPayment PaymentAllocation ThirdPartyPayment ThirdPartyConsistency
open PaymentComponents BookReceipt PerformanceCostConsistency
variable {K P I : Type} {s : Sales K P I} {t : Tender s}

variable (d : Debt) (p : Priority) (b : SarbashBasis)
local notation "E" => earlier d p OrdinaryPart.principal

theorem principal_change (x y : Nat) (le : x ≤ y) :
    (shares d x p b).performer ≠ (shares d y p b).performer ↔
      b = .independentUncompensatedInterest ∧ x < y ∧
      0 < d.principal ∧ E < y ∧ x < E + d.principal := by
  have h (n : Nat) : (moved d n p).principal = min d.principal (n - E) := each d n p .principal
  rw [principal_moved,principal_moved]
  cases b <;> simp [h] <;> omega

variable [DecidableEq P] (r : Route) (day : Nat) (t : Tender s)

theorem change_iff :
    (shares d (credit r day t) p b).performer ≠
      (shares d (credit (broad r) day t) p b).performer ↔
      report r day t = none ∧ b = .independentUncompensatedInterest ∧
      0 < d.principal ∧ E < r.cash.amount ∧ seen day r.receipts < E + d.principal := by
  by_cases eq : credit (broad r) day t = credit r day t
  · simp [eq,report]
  have gap := (divergence ..).mp eq
  obtain ⟨stranger,a,paid,lt⟩ := gap
  have low : credit r day t = seen day r.receipts := by
    simp [credit,a,stranger,ProperRecipient.Authority.bindsCreditor]
  have high : credit (broad r) day t = r.cash.amount := by
    simp [credit,broad,a,protectedByText,ProperRecipient.Authority.bindsCreditor,paid]
  rw [low,high,principal_change d p b _ _ (Nat.le_of_lt lt)]
  simp [lt,report,eq]

theorem at_handover :
    (∀ k, (shares d (credit r k t) p b).performer =
      (shares d (credit (broad r) k t) p b).performer) ↔
    (shares d (credit r r.cash.day t) p b).performer =
      (shares d (credit (broad r) r.cash.day t) p b).performer := by
  refine ⟨fun h => h _,fun h k => Classical.byContradiction fun diff => ?_⟩
  obtain ⟨gap,ind,pos,gt,lo⟩ := (change_iff ..).mp diff
  obtain ⟨stranger,a,paid,lt⟩ := (gap_iff ..).mp gap
  have earlierSeen := (seen_bounds r.receipts paid).1
  exact (change_iff ..).mpr ⟨(gap_iff ..).mpr ⟨stranger,a,Nat.le_refl _,
    Nat.lt_of_le_of_lt earlierSeen lt⟩,ind,pos,gt,Nat.lt_of_le_of_lt earlierSeen lo⟩ h

end Obligations.Audit.BookPayer
