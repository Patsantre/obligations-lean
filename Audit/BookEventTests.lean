import Audit.BookEventSource
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology Consistency
open Events Origin Identity
local notation "Q" => ctx policy
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable (delta : Observed)

theorem revision_origin (i : Bool) : FromArchive (archive delta.val) (revisions delta i) := by
  have bank : Events.bankAt (archive delta.val) (bankId bankEntry) = some bankEntry := by
    simp [Events.bankAt,archive,unique]
  have court : courtAt (archive delta.val) (courtId Q) = some Q := by
    simp [courtAt,archive,unique]
  have amt : amountAt (archive delta.val) (bankId bankEntry) = some delta.val := by
    rfl
  have observe : ∀ n : Int, some delta.val = some n →
      amountAt (archive delta.val) (bankId bankEntry) = some n := fun _ h => amt.trans h
  have p : Events.payment entries (debtOf limited) 2 = some limited := rfl
  cases i
  · exact ⟨⟨p,revision_check.2.1⟩,bank,court,observe⟩
  exact ⟨⟨p,revision_check.2.2.1⟩,bank,court,observe⟩

theorem revision_joint {I : Type} (kind : I → Bool) :
    Events.joint (fun i => revisions delta (kind i)) := by
  apply filed_joint (archive delta.val) _ (fun i => revision_origin delta (kind i))
  have ok : (Q).terms.record ≠ none := by intro h; cases h
  intro i
  cases kind i <;> exact ok

theorem endpoints_joint :
    Events.joint (revisions ⟨0,by decide⟩) ∧ Events.joint (revisions ⟨30,by decide⟩) :=
  ⟨revision_joint ⟨0,by decide⟩ (id : Bool → Bool),revision_joint ⟨30,by decide⟩ (id : Bool → Bool)⟩

end Obligations.Audit.BookFill.ChargeTests
