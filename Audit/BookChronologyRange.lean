import Audit.BookChronology
namespace Obligations.Audit.BookChronology
open Surety Security Consistency Composition SuretyConsistency
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (f : RecoveryFile Id Party) (cut : Moment) (day : Nat)

variable (xs : List (Filing Id Party)) (amount : Nat)

def evidence (t : State) : Assessment FilingBounds Unit :=
  ⟨⟨amount,t.2.1,t.2.2,t.1⟩,cut,⟨day,cut.withinDay⟩,()⟩

def lo (t : State) := min amount t.2.1
def hi (t : State) := min amount (t.2.2 + t.1)

theorem range (t : State) (n : Nat) :
    Witness filingModel (evidence cut day amount t) n ↔ lo amount t ≤ n ∧ n ≤ hi amount t := by
  refine ⟨fun h => h.1,fun v => ⟨v,?_⟩⟩
  intro _ _ g rule
  cases g with
  | exactAmount k => exact ((filing_unique _ _).mp rule).2 _ v
  | atLeast k => exact Nat.le_trans rule v.1
  | atMost k => exact Nat.le_trans v.2 rule
  | unresolved => trivial

theorem uncertain (t : State) :
    filingModel.gap (evidence cut day amount t) () ↔ lo amount t < hi amount t := by
  change (∃ x y, (lo amount t ≤ x ∧ x ≤ hi amount t) ∧
    (lo amount t ≤ y ∧ y ≤ hi amount t) ∧ x ≠ y) ↔ _
  constructor
  · rintro ⟨x,y,h,g,ne⟩
    omega
  · intro h
    exact ⟨_,_,⟨Nat.le_refl _,Nat.le_of_lt h⟩,⟨Nat.le_of_lt h,Nat.le_refl _⟩,Nat.ne_of_lt h⟩

def decision (t : State) : Except EndIssue (CreditorClaims Party) :=
  if lo amount t = hi amount t then .ok (result f (lo amount t))
  else if min amount t.2.2 < hi amount t then .error .simultaneousEvents
  else .error .filingScopeUnresolved

theorem decision_exact (d : DemandFacts) (order : Imputation)
    (sel : f.terms.selects f.loan.id f.loan.debtor f.loan.creditor = true)
    (ended : cut.day ≤ day) (run : f.collectiblePrincipal day d none order = .ok amount)
    (t : State) (seen : scan f cut day xs ⟨0,0,0⟩ = .ok t) :
    creditorClaims f day (.debtorLiquidated cut) xs d none order = decision f amount t := by
  rw [actual f cut day xs amount d order sel ended run]
  simp only [resolve,seen,bind,Except.bind,resolveFiledPrincipal,decision,lo,hi]
  by_cases e : min amount t.2.1 = min amount (t.2.2 + t.1)
  · rw [if_pos e,if_pos e]; rfl
  rw [if_neg e,if_neg e]
  by_cases g : min amount t.2.2 < min amount (t.2.2 + t.1)
  · rw [if_pos g,if_pos g]
  rw [if_neg g,if_neg g]

theorem endpoints (t : State) (ok : t.2.1 ≤ t.2.2) :
    Witness filingModel (evidence cut day amount t) (lo amount t) ∧
    Witness filingModel (evidence cut day amount t) (hi amount t) := by
  rw [range,range]
  unfold lo hi
  omega

theorem error_exact (t : State) (ok : t.2.1 ≤ t.2.2) :
    (∃ err, decision f amount t = .error err) ↔ filingModel.gap (evidence cut day amount t) () := by
  rw [uncertain]
  have le := ((range cut day amount t _).mp (endpoints cut day amount t ok).1).2
  unfold decision
  split
  · simp; omega
  split <;> simp <;> omega

end Obligations.Audit.BookChronology
