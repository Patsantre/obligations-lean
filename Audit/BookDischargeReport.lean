import Audit.BookDischargeRepeat
namespace Obligations.Audit.BookDischarge
open Surety Surety.Deadline Surety.Change
variable {K P : Type} [DecidableEq K] [DecidableEq P]

open BookFill BookFill.ChargeTests Consistency Composition
open BookCashBankTests (L over)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => priceBlock String
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)

structure Docket where
  limit : Nat
  revisions : List Nat
  payments : List Nat
  ordered : List Band
  earlier : List Band
  others : List Line
  claimed : Nat

def parts (amount : Nat) (s : Docket) : PrincipalParts :=
  let now := s.revisions.getLast?.getD amount
  let secured := min now (series amount s.limit s.revisions)
  ⟨secured,now-secured⟩

def row (s : Docket) (n : Nat) : Line :=
  ⟨.all n,s.earlier,s.ordered,s.claimed⟩

def supports (s : Docket) :=
  let p := parts (y .backing).1.principal.due s
  let line := row s (reduce p .unsecuredFirst s.payments).secured
  (∀ r ∈ s.others, r.pending.length = s.ordered.length) ∧
  ∃ k, k ≤ s.ordered.length ∧ agrees (line :: s.others) k

def validDocket (s : Docket) :=
  let p := parts 290 s
  let line := row s (min p.secured (p.secured+p.unsecured-total s.payments))
  (∀ r ∈ s.others, r.pending.length = s.ordered.length) ∧
  together s.ordered.length (line :: s.others) = true

theorem docket_iff (h : Block.solved T BookReadings.sarbash J (priceSource invoice true 50) y)
    (s : Docket) : supports y s ↔ validDocket s := by
  obtain ⟨_,_,_,_,d,_,_⟩ := price_balance (L over) invoice true 50 T BookReadings.sarbash invoice_link y h
  change _ = 290 at d
  simp only [supports,validDocket,d,history,uncoveredIsPaidFirst,common]
  simp only [together,
    List.all_eq_true,beq_iff_eq,agrees]

end Obligations.Audit.BookDischarge
