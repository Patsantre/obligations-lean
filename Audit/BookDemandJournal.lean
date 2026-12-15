import Audit.BookDemandGroup
namespace Obligations.Audit.BookDemand
open PluralObligation
open BookRemedies (Reorder)
open Account (ExternalEvent)
variable {n face : Nat}

open BookFill BookFill.ChargeTests Consistency Composition
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => groupBlock groupCase
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)

structure Entry where
  events : List (ExternalEvent 2)
  left : Nat

def base : Ledger 2 50 := (Account.start .solidaryDebtors).post 0 40

def extendsJoint (s : Entry) :=
  base.remaining = (y .joint).balance ∧ valid base s.events ∧
  ∀ i, (replay base s.events).claimAmount i = s.left ∧
    s.left + cash s.events = (y .joint).balance

def auditEntry (s : Entry) :=
  positive s.events ∧ need s.events ≤ 10 ∧ s.left + cash s.events = 10

theorem journal_iff (h : Block.solved T BookReadings.sarbash J (groupSource groupCase) y)
    (s : Entry) : extendsJoint y s ↔ auditEntry s := by
  obtain ⟨eq,_⟩ := shares_test y h
  have b : base.remaining = 10 := rfl
  unfold extendsJoint auditEntry
  simp only [eq,exact_threshold,each_debtor,b,true_and]
  constructor
  · exact fun g => ⟨g.1.1,g.1.2,(g.2 0).2⟩
  rintro ⟨p,q,z⟩
  exact ⟨⟨p,q⟩,fun _ => ⟨by omega,z⟩⟩

theorem personal_limit (h : Block.solved T BookReadings.sarbash J (groupSource groupCase) y) :
    valid base (sendTo [0,1] 10) ∧ (y .joint).passes 0 10 ∧ ¬ (y .joint).passes 1 10 := by
  obtain ⟨_,_,_,_,_,p,q⟩ := shares_test y h
  exact ⟨(any_group _ _ _ _).mpr ⟨by decide,by decide⟩,p,q⟩

end Obligations.Audit.BookDemand
