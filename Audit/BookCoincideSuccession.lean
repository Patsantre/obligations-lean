import Audit.BookCoincideRows
import Audit.BookPairSingle
namespace Obligations.Audit.BookCoincide
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookParties ClaimTransfer ClaimTransfer.Statutory
open Surety (Moment)
variable {K P I A : Type}

theorem succession [DecidableEq K] [DecidableEq P] [DecidableEq I]
    (s : Succession K P I) (cut known : Moment) (payments : List (AllocatedPayment K P I))
    (perform : I → Nat → A) (xs : List (Obligation P A))
    (run : s.claimsAt cut known payments perform = .ok xs) : faithful xs := by
  simp only [Succession.claimsAt,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at run
  repeat' first | split at run | contradiction
  cases run
  rename_i result
  rw [faith_iff]
  unfold outward
  simp only [BookPair.reverse_mem]
  apply traverse outward _ _ _ _ (by simp [outward]) result
  rintro ⟨e,n⟩ _ ys prior z h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h
  · contradiction
  split at h
  · rename_i hit
    cases h
    intro x m
    cases m with
    | head => exact acquired _ _ _ _ hit
    | tail _ t => exact prior _ t
  cases h
  exact prior

end Obligations.Audit.BookCoincide
