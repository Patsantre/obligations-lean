import Audit.BookPriorityClaimDistribution
namespace Obligations.Audit.BookPriorityClaim
open PluralObligation SolidaryCreditors
variable {n face : Nat}

open BookFill BookFill.ChargeTests Consistency Composition
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => groupBlock groupCase
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)



structure Report where
  dates : Terms 2
  possible : List (Demand 2)
  seen : List (Observation 2)
  last : Nat

def matchesReport (s : Report) :=
  feasible s.dates s.possible (⟨s.last,.competing⟩ :: s.seen) = true

def compatibleHistory (s : Report) :=
  ∃ ds, explains s.dates s.possible (⟨s.last,(y .competing).route⟩ :: s.seen) ds ∧
  (checkRecipient claimPool.parties (direction s.dates ds s.last)
    claimPool.target claimPool.actual claimPool.authority).map
      (fun _ => BookCoDebtors.remaining co - claimPool.amount) = (y .competing).balance

theorem report_iff (h : Block.solved T BookReadings.sarbash J (groupSource groupCase) y)
    (s : Report) : compatibleHistory y s ↔ matchesReport s := by
  obtain ⟨_,_,a,b,_⟩ := group_read groupCase T BookReadings.sarbash y h
  unfold compatibleHistory matchesReport
  rw [a,b,feasible_iff]
  constructor
  · exact fun ⟨ds,m,_⟩ => ⟨ds,m⟩
  rintro ⟨ds,m⟩
  refine ⟨ds,m,?_⟩
  have e : direction s.dates ds s.last = .competing :=
    m.2 ⟨s.last,.competing⟩ (List.mem_cons.mpr (.inl rfl))
  rw [e]
  rfl

end Obligations.Audit.BookPriorityClaim
