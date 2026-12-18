import Audit.BookFaultCutsShared
namespace Obligations.Audit.BookFaultCuts
open Damages BookMixedRisk
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (a b c rule : Option Bool) (retained left : Nat)

open BookPointLoss (indemnity date)
open BookOverdue (day)
local notation "At" => BookFaultCuts.shared part objected intact yes seq
local notation "Valid" => At (some true) (some true) (some true)

theorem examples105 :
    Valid (some false) 2300 200 ∧ Valid (some false) 2450 350 ∧
    ¬ Valid (some false) 2299 199 ∧ ¬ Valid (some false) 2451 351 ∧
    ¬ Valid (some true) 2350 250 ∧ ¬ Valid none 2350 250 := by
  simp only [← BookFaultCuts.decision105]
  decide

theorem inverse105 (h : At a b c rule retained left) :
    ∃ o, o ≤ 150 ∧ BookSecondary.remainder 550 200 150 o = left ∧ retained = 2300+o ∧
      ∀ j, j ≤ 150 → BookSecondary.remainder 550 200 150 j = left → j = o := by
  have p := (rangeOf part objected intact yes seq left).mp h.1
  obtain ⟨o,small,eq,u⟩ := BookBalanceCuts.inverse105 part objected intact yes seq
    100 100 200 150 left h.1 (by omega)
  change BookSecondary.remainder 550 200 150 o = left at eq
  change o ≤ 150 at small
  have g := (BookFaultCuts.decision105 part objected intact yes seq a b c rule retained left).mpr h
  rw [accept,decide_eq_true_eq] at g
  exact ⟨o,small,eq,by unfold BookSecondary.remainder at eq; omega,u⟩

theorem boundary105 (x : ClaimTransfer.File Nat Nat Nat) (k : Indemnity.ContractKind) :
    (accept a b c rule retained left = true ↔ At a b c rule retained left) ∧
    (At a b c rule retained left → ∃ o, o ≤ 150 ∧ BookSecondary.remainder 550 200 150 o = left ∧ retained = 2300+o ∧
      ∀ j, j ≤ 150 → BookSecondary.remainder 550 200 150 j = left → j = o) ∧
    (BookPointLoss.fault (some (BookPointLoss.date 5)) .pending .pending).decide
      (BookPointLoss.date 2) (BookPointLoss.date 4) = .pending ∧
    (BookPointLoss.fault (some (BookPointLoss.date 5)) .pending .pending).decide
      (BookPointLoss.date 2) (BookPointLoss.date 5) = .faultNotRebutted ∧
    (LimitTerms.mk (Ref.mk 1 2 3 (4 : Nat) 5 (BookPointLoss.date 2)) none
      (some ⟨6,BookPointLoss.date 1,retained,BookPointLoss.no,BookPointLoss.no,
        .decided true (BookPointLoss.date 2),BookPointLoss.no,none⟩)).clauseStatus
        (BookPointLoss.date 2) (BookPointLoss.date 3) = .void401 ∧
    blocked.refusal scope (day 7) demand (day 12) (day 20) = .ok false ∧
    blocked.creditorAward 2 [6] scope (day 8) (day 12) (day 20) excuse mistaken Prod.mk =
      .error .scope ∧
    ((indemnity k).covered (date 6) (date 10) = .ok true ↔ k ≠ .other) ∧
    (indemnity k).awarded (date 6) (date 10) =
      (indemnity k).contractAmount (date 6) (date 10) ∧
    transfer x retained 2100 = .error .scope ∧
    BookIndemnify.calculate true 40 80 .pending = .ok 80 ∧
    BookIndemnify.calculate false 40 80 .pending = .error (.loss "B") ∧
    BookIndemnify.calculate false 80 80 .pending = .ok 80 := by
  obtain ⟨p,q,r⟩ := closure retained
  exact ⟨BookFaultCuts.decision105 ..,inverse105 part objected intact yes seq a b c rule retained left,
    p,q,r,without.2.1,without.2.2,eligible k,separate k,noThird x retained 2100,distinction⟩
end Obligations.Audit.BookFaultCuts
