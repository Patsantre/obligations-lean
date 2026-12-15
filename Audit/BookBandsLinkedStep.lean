import Audit.BookBandsLinkedCertain
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety BookChronology
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
  (out : PostedPayments Id Party) (m : Moment) (day : Nat) (s : Filing Id Party)

theorem one_floor :
    let z := summaryOf out m day [s]
    z.2.1 ≤ s.principalClaimed ∧ (s.atTime = m → z.2.1 = 0) := by
  have h := (summary_ok out m day [s]).1
  unfold scan at h
  rw [List.forIn_cons] at h
  unfold BookChronology.step at h
  dsimp only at h
  split at h
  · have eq : (Except.ok (MProd.mk 0 (MProd.mk 0 0)) : Except EndIssue State) =
        .ok (summaryOf out m day [s]) := h
    rw [← Except.ok.inj eq]
    simp
  split at h
  · rename_i e
    simp only [e,bind,Except.bind] at h
    simp [pure,Except.pure] at h
    rw [← h]
    simp
  · rename_i e
    simp only [bind,Except.bind] at h
    simp [pure,Except.pure] at h
    rw [← h]
    simp [e]
    split <;> omega

end Obligations.Audit.BookBands
