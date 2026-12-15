import Audit.BookForfeitJudgment
namespace Obligations.Audit.BookForfeit
open Penalty CurrencyClause
variable {K P : Type}

open BookFill BookFill.ChargeTests Consistency Composition
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => priceBlock String
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)

structure Ruling where
  claim : Claim
  period : Period
  day : Nat
  due : Nat
  contribution : Option Contribution404
  after : Nat
  facts : Findings
  limit : Nat
  unit : MinimumUnitReading
  paid : Nat
  loss : Nat
  outstanding : Nat

def withFinal (s : Ruling) : Claim :=
  {s.claim with file := {s.claim.file with entries :=
    ⟨s.period,s.day,s.due*10000⟩ :: s.claim.file.entries}}

def amount (s : Ruling) : Accrued := ⟨s.claim.origin,s.due⟩

def feasible (s : Ruling) :=
  justified y (withFinal s) ∧ residual (amount s) s.contribution s.after ∧
  ∃ n, decideAmount (amount s) s.contribution s.facts (some n) s.limit s.unit =
    .ok ⟨s.due,s.after,n⟩ ∧
    let c := (Decision.mk s.due s.after n).compensation .offset s.loss
    c.penalty + c.damages - s.paid = s.outstanding

def interval (s : Ruling) :=
  matchesClaim (withFinal s) ∧ residual (amount s) s.contribution s.after ∧
  ∃ n, permits s.after s.limit (s.facts.review s.claim.origin) s.unit n ∧
    max n s.loss - s.paid = s.outstanding

theorem ruling_iff (h : Block.solved T BookReadings.sarbash J (priceSource invoice true 50) y)
    (s : Ruling) : feasible y s ↔ interval s := by
  unfold feasible interval
  rw [claim_iff y h]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro e
  apply exists_congr
  intro n
  exact and_congr (amount_iff (amount s) s.contribution s.after e s.facts s.limit s.unit n)
    (by simp only [offsetPaysGreater])

end Obligations.Audit.BookForfeit
