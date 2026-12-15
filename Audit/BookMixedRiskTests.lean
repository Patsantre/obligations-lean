import Audit.BookMixedRiskAmount
namespace Obligations.Audit.BookMixedRisk
open Damages CreditorConduct Responsibility
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {K P A : Type} [DecidableEq K] [DecidableEq P]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def run (business careful : Bool) (why : Reason) (base left paid : Nat) : List Nat :=
  match award business careful why base left paid with
  | .error (.conflictingEntry 6) => [1]
  | .error _ => [99]
  | .ok x => [0,x.furtherReduction404,x.damages,if x.damagesDuty.isSome then 1 else 0]

theorem mandatory (base left paid : Nat) (lt : left < base) :
    (award false false shared base left paid).map (fun x => (x.furtherReduction404,x.damages)) =
      .ok (base-left,left-paid) ∧
    (award true true shared base left paid).map (fun x => (x.furtherReduction404,x.damages)) =
      .ok (base-left,left-paid) :=
  net shared base left paid (by omega) (by omega) (.inr ⟨rfl,by omega⟩)

theorem optional (base left paid : Nat) (pos : base ≠ 0) (bound : left ≤ base) :
    (award false false omitted base left paid).map (fun x => (x.furtherReduction404,x.damages)) =
      .ok (base-left,left-paid) ∧
    (award true true omitted base left paid).map (fun x => (x.furtherReduction404,x.damages)) =
      .ok (base-left,left-paid) :=
  net omitted base left paid pos bound (.inl rfl)

theorem boundary :
    run true true shared 100 100 10 = [1] ∧ run true true omitted 100 100 10 = [0,0,90,1] ∧
    run true true shared 100 70 10 = [0,30,60,1] ∧ run false true shared 100 70 10 = [0,0,0,0] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookMixedRisk
