import Audit.BookJointBasisPair
namespace Obligations.Audit.BookJointBasis
open PluralObligation
variable {n m : Nat}

open BookFill BookFill.ChargeTests Consistency Composition
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => groupBlock groupCase
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)

structure Record where
  facts : File Fact
  balance : Nat
  creditor : Regime

def compatible (s : Record) :=
  (s.balance = 25 ∧ possible s.facts .several s.creditor) ∨
  (s.balance = 10 ∧ possible s.facts .solidary s.creditor)

def explains (s : Record) :=
  ∃ v, consistent s.facts v ∧ (result v).2 = s.creditor ∧
    s.balance = match (result v).1 with
      | .several => sumMembers 2 (y .shares)
      | .solidary => (y .joint).balance

theorem explains_iff (h : Block.solved T BookReadings.sarbash J (groupSource groupCase) y)
    (s : Record) : explains y s ↔ compatible s := by
  obtain ⟨a,b,_⟩ := shares_test y h
  unfold explains
  rw [a,b]
  constructor
  · rintro ⟨v,hv,hc,hb⟩
    cases e : (result v).1 with
    | several => exact .inl ⟨by simpa [e] using hb,v,hv,Prod.ext e hc⟩
    | solidary => exact .inr ⟨by simpa [e] using hb,v,hv,Prod.ext e hc⟩
  rintro (⟨hb,v,hv,e⟩|⟨hb,v,hv,e⟩) <;>
    exact ⟨v,hv,by rw [e],by simpa [e] using hb⟩

end Obligations.Audit.BookJointBasis
