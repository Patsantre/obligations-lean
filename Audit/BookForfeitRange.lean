import Audit.BookForfeitRuling
namespace Obligations.Audit.BookForfeit
open Penalty CurrencyClause
variable {K P : Type}

def low (r limit : Nat) (rev : Review) :=
  if r = 0 then 0 else if rev = .mayReduce then max 1 (min r limit) else r

def high (r limit : Nat) (rev : Review) :=
  if rev = .mayReduce ∧ limit < r ∧ 1 < r then r-1 else r

theorem endpoints (r lim n : Nat) (v : Review) (u : MinimumUnitReading) :
    permits r lim v u n ↔ ¬ blocked r lim v u ∧ low r lim v ≤ n ∧ n ≤ high r lim v := by
  cases v <;> cases u <;> simp [permits,blocked,low,high] <;> repeat' split
  all_goals omega

theorem after_payment (r lim loss paid out : Nat) (v : Review) (u : MinimumUnitReading) :
    (∃ n, permits r lim v u n ∧ max n loss - paid = out) ↔
      ¬ blocked r lim v u ∧ max (low r lim v) loss - paid ≤ out ∧
        out ≤ max (high r lim v) loss - paid := by
  simp only [endpoints]
  constructor
  · rintro ⟨n,⟨a,b,c⟩,e⟩
    exact ⟨a,by omega⟩
  rintro ⟨a,b,c⟩
  have valid : low r lim v ≤ high r lim v := by
    unfold low high
    repeat' split
    all_goals simp_all <;> omega
  refine ⟨max (low r lim v) (min (high r lim v) (out+paid)),⟨a,by omega⟩,by omega⟩

def exactRange (s : Ruling) :=
  let v := s.facts.review s.claim.origin
  matchesClaim (withFinal s) ∧ residual (amount s) s.contribution s.after ∧
  ¬ blocked s.after s.limit v s.unit ∧
  max (low s.after s.limit v) s.loss - s.paid ≤ s.outstanding ∧
  s.outstanding ≤ max (high s.after s.limit v) s.loss - s.paid

open BookFill BookFill.ChargeTests Consistency Composition
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => priceBlock String
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited

theorem range_iff (y : Block.values J)
    (h : Block.solved T BookReadings.sarbash J (priceSource invoice true 50) y)
    (s : Ruling) : feasible y s ↔ exactRange s := by
  rw [ruling_iff y h]
  simp only [interval,exactRange,after_payment]

end Obligations.Audit.BookForfeit
