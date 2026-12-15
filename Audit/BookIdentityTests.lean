import Audit.BookIdentityPair
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology Consistency BookSuretyPayment Portfolio
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

open Identity (links sameSnapshot consistentFacts planOf)

theorem snapshot_pair (i j : Bool) : sameSnapshot (casePair i) (casePair j) ↔ i = j := by
  constructor
  · intro key
    have e := key.2.2
    cases i <;> cases j <;> first | rfl | exact False.elim (by contradiction)
  rintro rfl
  exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

theorem pair_scope (h : Bool → Lawsuits String String) : consistentFacts casePair h := by
  constructor
  · intro i j _
    cases i <;> cases j <;> rfl
  intro i j same
  cases (snapshot_pair i j).mp same
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem identity_control :
    links casePair (false,.credit) (true,.credit) ∧
    ¬ links casePair (false,.surviving) (true,.surviving) ∧
    ¬ links casePair (false,.untouched) (true,.untouched) ∧
    JointlyRealizable (Portfolio.combined pairPlan (links casePair) (fun _ => True)) := by
  refine ⟨⟨rfl,⟨rfl,rfl⟩,rfl⟩,fun h => Bool.false_ne_true ((snapshot_pair ..).mp h.2),
    fun h => Bool.false_ne_true h.2,?_⟩
  have eq : pairPlan = fun i => planOf (casePair i) := by
    funext i
    cases i <;> rfl
  rw [eq,Portfolio.joint_iff]
  exact fun h _ => (Portfolio.joint_iff ..).mp (Identity.shared_joint casePair) h (pair_scope h)

end Obligations.Audit.BookFill.ChargeTests
