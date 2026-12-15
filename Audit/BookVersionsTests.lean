import Audit.BookVersionsCourt
import Audit.BookVersionsRun
namespace Obligations.Audit.BookFill.Versions.Tests
open Consistency Composition BookReadings BookChronology Identity Documents
open ChargeTests BookSanctionTests Origin
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable (n : Pending) (first last : Observed)

theorem run_exact :
    run n.val first.val last.val = true ↔ JointlyRealizable (combined (records n first last)) := by
  rw [run,Versions.check_exact _ _ ids (by intro i; cases i <;> simp [ids]),mixed]
  constructor
  · rintro ⟨x,ok,eq⟩
    have same := eq false true
    have one : n.val = 16 := Option.some.inj (same.1 rfl)
    have a := (ok false).2.2.2 first.val rfl
    have b := (ok true).2.2.2 last.val rfl
    rw [same.2.1 rfl,same.2.2 rfl] at a
    exact ⟨one,a.symm.trans b⟩
  rintro ⟨award,e⟩
  obtain ⟨x,ok⟩ := Universal.viable (records n first last false)
  have legal : Documents.allowed (data n.val first.val last.val false) x := ok
  have same (i) : data n.val first.val last.val i = data n.val first.val last.val false := by
    cases i <;> simp [data,award,e]
  exact ⟨fun _ => x,fun i => (same i).symm ▸ legal,fun i j =>
    ⟨fun _ => congrArg Inputs.penalty ((same i).trans (same j).symm),fun _ => rfl,fun _ => rfl⟩⟩

theorem one_register :
    run n.val first.val last.val = true ↔
      ∃ (reg : Register String) (h : ∀ i, reflects (records n first last i) reg),
        resolved (original (records n first last)) (correction (records n first last))
          reg (fun i => h i.1) :=
  (run_exact ..).trans (all_replies _)

end Obligations.Audit.BookFill.Versions.Tests
