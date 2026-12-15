import Audit.BookZeroBaseFile
namespace Obligations.Audit.BookZeroBase
open Damages CreditorConduct
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
variable {K P : Type} [DecidableEq K] [DecidableEq P]

variable {Act : Type} (c : Responsibility.Case K P) (f : File K P)
    (occurred : Option (Ref K P)) (cut known : Moment) (pay : K → Nat → Act)

def breach := occurred.map fun r => Breach.mk r (c.decide r.occurred known).liability

def checked : Except (Issue K) (Award P Act) := do
  let g ← c.fileAt f known
  strict g (breach c occurred known) cut known pay

theorem checked_iff (x : Award P Act) :
    checked c f occurred cut known pay = .ok x ↔
      c.award f occurred cut known pay = .ok x ∧ ∃ g,
        c.fileAt f known = .ok g ∧ audit g (breach c occurred known) cut known = none := by
  cases e : c.fileAt f known <;>
    simp [checked,Responsibility.Case.award,e,bind,Except.bind,exact,breach]

open BookMixedRisk
def dossier (why : Reason) (base stated left paid atDay : Nat) : File Nat Nat :=
  {file why base left paid with creditorConduct :=
    [{review why stated left with order := some ⟨stated,left,t atDay⟩}]}

def run (strictMode business careful : Bool) (why : Reason) (base stated left paid atDay : Nat) :=
  let m := assess business careful
  let d := dossier why base stated left paid atDay
  let ans := if strictMode then checked m d (some event) (t 7) (t 7) Prod.mk
    else m.award d (some event) (t 7) (t 7) Prod.mk
  match ans with
  | .ok x => [0,x.furtherReduction404,x.damages,if x.damagesDuty.isSome then 1 else 0]
  | .error (.conflictingEntry 6) => [1]
  | .error (.factNeeded 6) => [2]
  | .error .chronology => [3]
  | .error _ => [99]

theorem boundary  :
    run false false false shared 0 0 1 0 5 = [0,0,0,0] ∧
    run true false false shared 0 0 1 0 5 = [1] ∧
    run true true true shared 0 0 1 0 5 = [1] ∧
    run true true true shared 0 0 1 0 8 = [0,0,0,0] ∧
    run true false true shared 0 0 1 0 5 = [0,0,0,0] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookZeroBase
