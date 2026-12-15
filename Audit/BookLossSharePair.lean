import Audit.BookLossShareSettlement
namespace Obligations.Audit.BookLossShare
open PluralObligation Recourse
open BookMatrix (drop fill erase plus minus fill_spec single point le_total)
variable {n face : Nat}

open BookFill BookFill.ChargeTests Consistency Composition
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => groupBlock groupCase
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)


structure PairReport where
  counter : Nat
  unused : Nat
  recovered : Nat
  lost : Nat
  payerCost : Nat

def matchesPair (s : PairReport) :=
  50 ≤ s.counter ∧ s.unused + 50 = s.counter ∧
  s.recovered + s.lost = 25 ∧ s.payerCost = 25 + s.lost

def pairOutcome (s : PairReport) :=
  let pair := effectiveSetoff (start 2 50) 0 s.counter
  pair.1.attributed 0 = 50 ∧ pair.1.remaining = (y .recourse).externalBalance ∧
  pair.2 = s.unused ∧ (y .recourse).internalBalance 1 = some (s.recovered + s.lost) ∧
  ∃ b, bonus (1 : Fin 2) s.lost b ∧
    burden (Division.equal 2 25) 1 s.lost b 0 = s.payerCost ∧
    burden (Division.equal 2 25) 1 s.lost b 1 = s.recovered

theorem pair_iff (h : Block.solved T BookReadings.sarbash J (groupSource groupCase) y)
    (s : PairReport) : pairOutcome y s ↔ matchesPair s := by
  obtain ⟨_,_,_,a,b,_⟩ := shares_test y h
  have bal : (start 2 50).remaining = 50 := rfl
  have ⟨x,z,_⟩ := extinguish (start 2 50) 0 s.counter
  rw [bal] at x z
  have cost (v : Fin 2 → Nat) (hv : bonus 1 s.lost v) :
      burden (Division.equal 2 25) 1 s.lost v 0 = 25 + s.lost := by
    have e := (exact_at (Division.equal 2 25) 1 s.lost 0 (by decide) _).mp ⟨v,hv,rfl⟩
    simpa [Division.equal,Nat.mod_one] using e
  simp only [pairOutcome,matchesPair,a,b,x,z,Option.some.injEq]
  constructor
  · rintro ⟨_,e,q,w,v,hv,u,_⟩
    rw [cost v hv] at u
    omega
  rintro ⟨p,q,r,t⟩
  obtain ⟨v,hv⟩ := exists_bonus (1 : Fin 2) s.lost (by decide)
  refine ⟨(full 0 s.counter p).1,by omega,by omega,by omega,v,hv,(cost v hv).trans t.symm,?_⟩
  rw [failed_cost _ _ _ _ hv]
  change 25 - s.lost = s.recovered
  omega

end Obligations.Audit.BookLossShare
