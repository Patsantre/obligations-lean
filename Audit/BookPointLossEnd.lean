import Audit.BookPointLossBack
import Obligations.Impossibility
import Obligations.PublicAct
namespace Obligations.Audit.BookPointLoss
open Damages
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {K P A : Type} [DecidableEq K] [DecidableEq P]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem contribution (r : CreditorConduct.Review K P) :
    ({r with
      evidenceClosed := none,target := .allDamages,
      reasons := [.sharedBreach yes yes yes]}).power (date 3) = .mustReduce ∧
    (fault (some (date 3)) no no).decide (date 2) (date 3) = .culpable ∧
    ({fault (some (date 3)) yes yes with
      factsAt := fun _ => {wrongful := yes,inBusiness := yes,care := ⟨yes,yes⟩}}).decide
        (date 2) (date 3) = .businessRisk := by exact ⟨rfl,rfl,rfl⟩

open Discharge

theorem noRecord [DecidableEq A] (a : UnilateralExercise.Agreement P A)
    (n : UnilateralExercise.Notice a) (act : A) (target : Target String P)
    (id basis : String) (extent : Extent) (order : Nat)
    (h : a.reference ≠ target.contract ∨ n.act ≠ act ∨ a.effectiveDay n = none) :
    noticeRecord a n act target id basis extent order = none := by
  rcases h with e|e|e <;> simp [noticeRecord,e]

theorem before (b : Book K P) (e : Consequence K P A) (cut seen : Moment)
    (clock : seen.before cut = false) (early : cut.before e.arises = true) :
    b.consequence e cut seen = .ok none := by
  simp [Book.consequence,clock,early,bind,Except.bind,pure,Except.pure]

def target : Target String Nat := ⟨"sale","item",1,2⟩
def book : Book String Nat :=
  let r := Ref.mk target.contract target.duty "late" 1 2 (date 10)
  {duties := [⟨{schedule := ⟨r,date 1,1,[⟨date 10,1⟩],[],date 20⟩},false⟩]}

def loss (cause : Evidence) : Impossibility.Loss Nat :=
  {id := "loss",target,when := date 5,occurred := yes,means := ⟨no,no,yes⟩,
   debtorRisk := .assessed no,otherCreditorRisk := no,creditorCausedByFault := cause}

def status (cause : Evidence) :=
  ((loss cause).apply book (date 6) (date 8)).map fun r => (r.creditorAnswers,r.debtorAnswers)

theorem risk : status yes = .ok (true,false) ∧ status no = .ok (false,false) := by
  exact ⟨rfl,rfl⟩

def ban (cause : Evidence) : PublicAct.Ban Nat :=
  {id := "ban",issuer := ⟨.state,4,3⟩,target,extent := .whole,issued := date 3,
   starts := date 5,binding := yes,prevents := yes,legalAlternative := no,
   causedByDebtorWrong := cause,lift := none,agreementExcludesRevival := no,natureExcludesRevival := no}

def outcome (cause : Evidence) := ((ban cause).assess book (date 6) (date 8)).map PublicAct.Assessment.status

theorem retained : outcome yes = .ok .retainedForWrongdoing ∧ outcome no = .ok .extinguished ∧
    outcome .pending = .error (.factNeeded "ban") := by exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookPointLoss
