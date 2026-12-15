import Audit.BookEventTests
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology Consistency
open Events Origin Identity
local notation "Q" => ctx policy
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable (delta : Observed)

def extracts : Bool → Lawsuits String String
  | false => [suit]
  | true => [suit,suit]

local notation "DS" => books (fun _ : Bool => revisions delta false)

theorem duplicate_visible :
    historiesFrom DS extracts ∧ ¬ consistentFacts DS extracts ∧
    Events.joint (fun _ : Bool => revisions delta false) := by
  refine ⟨?_,?_,revision_joint delta (fun _ : Bool => false)⟩
  · refine ⟨[(8,suit)],?_⟩
    intro i s _
    have day : ((DS) i).day = 8 := rfl
    rw [day]
    cases i <;> simp [extracts,visible,and_assoc]
  intro old
  have bad := (old.2 false true ⟨⟨rfl,rfl⟩,rfl,rfl⟩).2.2.2
  have len : 1 = 2 := congrArg List.length bad
  contradiction

def disclosed : Bool → Lawsuits String String
  | false => []
  | true => [later]

theorem late_notice :
    historiesFrom (books (revisions delta)) disclosed ∧ Events.joint (revisions delta) := by
  refine ⟨⟨[(9,later)],?_⟩,revision_joint delta (id : Bool → Bool)⟩
  intro i s _
  cases i
  · change s ∈ ([] : Lawsuits String String) ↔ visible [(9,later)] 8 s
    simp [visible,and_assoc]
  change s ∈ [later] ↔ visible [(9,later)] 9 s
  simp [visible,and_assoc]

end Obligations.Audit.BookFill.ChargeTests
