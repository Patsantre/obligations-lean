import Audit.BookForceTests
import Obligations.PerformanceActors
namespace Obligations.Audit.BookStaff
open PerformanceActors Damages
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)

theorem independent {K P : Type} [DecidableEq K] [DecidableEq P] (x : Conduct K P)
    (cut known : Moment) (rule : Option (DirectRule K P)) (defect : Evidence)
    (emp : x.service.role = .employee) :
    ({x with directRule := rule, defectiveNonmoneyProvided := defect} : Conduct K P).resolve cut known =
      x.resolve cut known := by
  simp only [Conduct.resolve,emp]

def time : Moment := ⟨5,0⟩
def claim : Ref Nat Nat := ⟨0,1,2,10,20,time⟩
def evidence (v : Option Bool) : Evidence := (v.map (fun b => Evidence.decided b time)).getD .pending
def act (role : Role) (a b c law defect : Option Bool) : Conduct Nat Nat :=
  ⟨claim,4,30,time,⟨0,1,10,30,role,time,none,evidence a⟩,evidence b,evidence c,evidence defect,
    some ⟨5,claim,30,evidence law⟩⟩
def run (role : Role) (a b c law defect : Option Bool) :=
  match (act role a b c law defect).resolve time time with
  | .ok (some r) => r.claim.debtor
  | .ok none => 0
  | .error (.factNeeded n) => n
  | .error _ => 99

theorem classified (a b c : Option Bool) :
    run .employee a b c none none =
    if [a,b,c].contains (some false) then 0 else if [a,b,c].contains none then 4 else 10 := by
  cases a <;> cases b <;> cases c <;> repeat' first | rfl | cases ‹Bool›
end Obligations.Audit.BookStaff
