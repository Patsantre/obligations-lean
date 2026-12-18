import Audit.BookPauseCutsNotice
import Audit.BookPauseRoute

namespace Obligations.Audit.Evaluation140
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse

def route (v : GuaranteeResponse.Route Nat Nat) : Nat :=
  match v with
  | .ordinary .noBalance => 0
  | .ordinary _ => 1
  | .suspended .. => 2
  | _ => 3

def observe (z : GuaranteeResponse.Report Nat Nat) : List Nat :=
  let n := match z.review.outstanding with
    | some ⟨2,3,.perform ⟨.money 7,x⟩⟩ => x
    | none => 0
    | _ => 99
  [route (disposition {z.review with refusalReasons := []} z.suspension),n]

def run (k : Nat) : List Nat :=
  let f := BookReviewCuts.file (some true) true .linked .dispatch (some k) none
  match handle f BookPauseCuts.hold BookReviewCuts.now with
  | .ok (some z) => observe z
  | _ => []

set_option maxHeartbeats 18000000
#eval run 5
#reduce run 5
theorem computed : run 5 = [2,17] := by rfl
#print axioms computed
end Obligations.Audit.Evaluation140
