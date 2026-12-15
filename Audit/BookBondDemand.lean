import Audit.BookBondRoles
namespace Obligations.Audit.BookBond
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookParties Confusion
open Surety (Moment)
variable {P : Type}

variable [DecidableEq P] (b : Bond P) (cut : Moment) (d : Surety.DemandFacts)
  (o : BondPosition P)

def issuer (b : Bond P) := b.principal.chain.base.claim.debtor
def provider (b : Bond P) := b.surety.surety

def position (b : Bond P) (cut : Moment) (o : BondPosition P) :=
  o.againstIssuer = (if o.owner = issuer b then none else
    Money.paymentDuty (issuer b) o.owner id (if b.principal.dueDay < cut.day then o.principalBalance else 0)) ∧
  o.againstSurety = (if o.owner = provider b ∨ o.owner = issuer b then none else
    Money.paymentDuty (provider b) o.owner id o.coveredDue)

theorem read (h : b.atTime cut d = .ok o) : position b cut o :=
  BondConfusionConsistency.claims_of_position _ _ _ _ h

theorem primary (h : position b cut o) (x : Obligation P Nat) :
    o.againstIssuer = some x ↔
      o.owner ≠ issuer b ∧ b.principal.dueDay < cut.day ∧ 0 < o.principalBalance ∧
      x = ⟨issuer b,o.owner,.perform o.principalBalance⟩ := by
  rw [h.1]
  by_cases e : o.owner = issuer b
  · simp [e]
  rw [if_neg e]
  by_cases due : b.principal.dueDay < cut.day
  · by_cases z : o.principalBalance = 0
    · simp [due,z,Money.paymentDuty]
    simp [due,e,Money.paymentDuty,z,Nat.pos_of_ne_zero z,eq_comm]
  simp [due,Money.paymentDuty]

theorem security (h : position b cut o) (x : Obligation P Nat) :
    o.againstSurety = some x ↔
      o.owner ≠ provider b ∧ o.owner ≠ issuer b ∧ 0 < o.coveredDue ∧
      x = ⟨provider b,o.owner,.perform o.coveredDue⟩ := by
  rw [h.2]
  by_cases e : o.owner = provider b ∨ o.owner = issuer b
  · rw [if_pos e]
    rcases e with e|e <;> simp [e]
  rw [if_neg e]
  have k := not_or.mp e
  by_cases z : o.coveredDue = 0
  · simp [z,Money.paymentDuty]
  simp [k.1,k.2,Money.paymentDuty,z,Nat.pos_of_ne_zero z,eq_comm]

theorem parties_distinct (h : position b cut o) : separate o := by
  intro k x m
  cases k with
  | issuer =>
    obtain ⟨ne,_,_,rfl⟩ := (primary _ _ _ h x).mp m
    exact Ne.symm ne
  | security =>
    obtain ⟨ne,_,_,rfl⟩ := (security _ _ _ h x).mp m
    exact Ne.symm ne

theorem suspended (h : position b cut o) (positive : 0 < o.coveredDue)
    (outside : o.owner ≠ issuer b) :
    o.againstSurety = none ↔ o.owner = provider b := by
  rw [h.2]
  simp [outside,Money.paymentDuty,Nat.ne_of_gt positive]

end Obligations.Audit.BookBond
