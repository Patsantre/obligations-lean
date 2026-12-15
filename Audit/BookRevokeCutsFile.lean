import Audit.BookAutonomyCutsComplete
import Audit.BookRevokeEffect
namespace Obligations.Audit.BookRevokeCuts
open IndependentGuarantee IndependentGuarantee.Variation
open BookAutonomyCuts BookPromiseCuts
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def recordOf (power : Bool) (m : Medium) (assent : Bool) (x : Nat) : File Nat Nat :=
  {original := {indexed .bank with reservedPowers :=
      if power then [{scope := .revoke,withAssent := assent}] else []}
   givenToPrincipal := some ⟨1,1⟩
   caseData := dataAt x
   events := [
     ⟨⟨13,2⟩,.notice ⟨30,.revoke,⟨100,2,0,⟨13,1⟩,m,none,true,true⟩,
       .reserved,.laterDemands⟩⟩,
     ⟨⟨14,2⟩,.assent ⟨30,.beneficiary,⟨100,0,2,⟨14,1⟩,.paper,none,true,true⟩,true,false⟩⟩,
     ⟨⟨15,2⟩,.assent ⟨30,.principal,⟨100,1,2,⟨15,1⟩,.paper,none,true,true⟩,true,false⟩⟩]}

def ask (power : Bool) (m : Medium) (assent : Bool) (x n order : Nat) :=
  (recordOf power m assent x).claim ⟨request price n,order⟩ ⟨15,3⟩

def code : Except Error (Option (Obligation Nat (Transfer Nat))) → Nat
  | .ok none => 0
  | .ok (some ⟨2,0,.perform ⟨.money 7,v⟩⟩) => v
  | .error .collision => 100
  | _ => 101

inductive Slot where | before | same | after deriving DecidableEq

def index : Slot → Nat
  | .before => 1
  | .same => 2
  | .after => 3

inductive Outcome where | preserved | collision | withdrawn deriving DecidableEq

def outcome (power : Bool) (m : Medium) (assent : Bool) (s : Slot) :=
  if !power || m == .oral then Outcome.preserved
  else if !assent then Outcome.withdrawn
  else match s with
    | .before => .preserved
    | .same => .collision
    | .after => .withdrawn

def finish (v : Exposure) : Except Error (Option (Obligation Nat (Transfer Nat))) := do
  let n ← (do
    let a ← (tailResult v).mapError Error.source
    return a.elim 0 Exposure.onDemand : Except Error Nat)
  return obligation price n

def prediction (x n : Nat) : Outcome → Except Error (Option (Obligation Nat (Transfer Nat)))
  | .preserved => finish (netExposure (25-x) 0 0 n)
  | .collision => .error .collision
  | .withdrawn => .ok none

theorem raw (power : Bool) (m : Medium) (assent : Bool) (x n : Nat) (s : Slot) :
    ask power m assent x n (index s) = prediction x n (outcome power m assent s) := by
  cases power <;> cases m <;> cases assent <;> cases s <;> rfl

end Obligations.Audit.BookRevokeCuts
