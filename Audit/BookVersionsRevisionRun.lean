import Audit.BookVersionsRevisionTest
namespace Obligations.Audit.BookFill.Versions.Tests
open Consistency Composition BookReadings BookChronology Identity Documents
open ChargeTests BookSanctionTests Origin
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192


def tryRevision (locked : Bool) (n : Nat) (a b : Int) :=
  quick n a b || (!locked && quick 16 a b)

theorem tryRevision_exact (locked : Bool) (n : Pending) (first last : Observed) :
    tryRevision locked n.val first.val last.val = true ↔
      ∃ next, settlement (records n first last) (fun _ => locked = true) next := by
  have eq (m : Pending) : quick m.val first.val last.val = true ↔
      m.val = 16 ∧ first.val = last.val := by
    rw [quick_eq,run_exact,mixed]
  rw [provisional,tryRevision,Bool.or_eq_true,Bool.and_eq_true,eq n]
  have at16 : quick 16 first.val last.val = true ↔ first.val = last.val :=
    (eq sixteen).trans ⟨And.right,fun e => ⟨rfl,e⟩⟩
  rw [at16]
  cases locked <;> simp

end Obligations.Audit.BookFill.Versions.Tests
