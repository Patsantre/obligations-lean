import Audit.BookPostingsEvidence
namespace Obligations.Audit.BookPostings
open BookFill BookFill.ChargeTests BookReadings BookLedger
open BookCashContractTests (j)
open BookSemantic (Input)
open Surety (Moment)
set_option maxRecDepth 12288
set_option maxHeartbeats 4000000
local notation "terms₀" => (BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited)

def second (id : String) (t : Moment) (n : Nat) : BookCash.Paid String := ⟨id,t,n⟩
def collision := changeRows (some 85) [line 20, second "ещё" ⟨12,1⟩ 10] [other 15]
def ordered := changeRows (some 85) [line 20, second "ещё" ⟨12,3⟩ 10] [other 15]
def repeatRow := changeRows (some 85) [line 20,line 20] [other 15]
def conflict := changeRows (some 85) [line 20,line 10] [other 15]
def twice := changeRows (some 85) [line 20] [second "часть" ⟨12,2⟩ 15]

theorem collision_ok : PathOK collision :=
  ⟨path_ok.positive,path_ok.start,path_ok.clock,path_ok.distinct,path_ok.incoming,
   path_ok.different,path_ok.consent,path_ok.posted,path_ok.mode,path_ok.time,path_ok.later,
   path_ok.occurred,path_ok.knowledge,path_ok.accepted,path_ok.visible,path_ok.creditor,
   path_ok.predecessor,rfl,rfl,rfl⟩

theorem same_time : cash collision = .error (.ledger .ambiguousOrder) := by rfl
theorem resolved : cash ordered = .ok (receipt 30 40) := by rfl
theorem copied : cash repeatRow = .ok (receipt 20 50) := by rfl
theorem clash : cash conflict = .error (.ledger .conflict) := by rfl
theorem cross : cash twice = .error .scope := by rfl

theorem not_fresh : ¬ PathOK repeatRow ∧ ¬ PathOK conflict ∧ ¬ PathOK twice := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  all_goals
    have bad := h.fresh
    change false = true at bad
    contradiction

end Obligations.Audit.BookPostings
