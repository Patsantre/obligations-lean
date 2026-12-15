import Audit.BookPointLossPrice
import Obligations.Responsibility
import Obligations.DelayRemedies
import Obligations.LiabilityLimits
namespace Obligations.Audit.BookPointLoss
open Damages
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {K P A : Type} [DecidableEq K] [DecidableEq P]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def fault (closed : Option Moment) (x y : Evidence) : Responsibility.Case Nat Nat :=
  {ref := ⟨1,2,3,4,5,date 2⟩, closed,
   factsAt := fun _ => {wrongful := yes,inBusiness := no,care := ⟨x,y⟩}}

theorem care (x y : Evidence) (t : Moment) :
    (Responsibility.Care.mk x y).result t = some true ↔
      x.atTime t = some true ∧ y.atTime t = some true := by
  unfold Responsibility.Care.result
  cases a : x.atTime t <;> cases b : y.atTime t
  all_goals try rename_i u; cases u
  all_goals try rename_i u; cases u
  all_goals decide

theorem burden :
    (fault (some (date 5)) .pending .pending).decide (date 2) (date 4) = .pending ∧
    (fault (some (date 5)) .pending .pending).decide (date 2) (date 5) = .faultNotRebutted ∧
    (fault (some (date 5)) yes yes).decide (date 2) (date 5) = .noFault := by
  exact ⟨rfl,rfl,rfl⟩

theorem intent (n : Nat) :
    let l : LimitTerms Nat Nat :=
      {ref := ⟨1,2,3,4,5,date 2⟩,clause := some ⟨6,date 1,n,no,no,.decided true (date 2),no,none⟩}
    l.clauseStatus (date 2) (date 3) = .void401 := by rfl

theorem noReason (r : CreditorConduct.Review K P) (t : Moment) :
    ({r with reasons := []}).power t = .noGround := by rfl

theorem premature (c : Delay.Case K P) (part : Subsidiary.Portion) (start cut seen : Moment)
    (n : PerformanceAfterLiability.Refusal K P)
    (clock : seen.before cut = false) (early : n.effective.before start = true) :
    c.refusal part start n cut seen = .ok false := by
  simp [Delay.Case.refusal,clock,early,bind,Except.bind,pure,Except.pure]
  <;> split <;> rfl

theorem wrongSide (c : Delay.Case K P) (episode : K) (sources : List K)
    (part : Subsidiary.Portion) (start cut seen : Moment)
    (why : Delay.Excuse P) (f : File K P) (pay : K → Nat → A)
    (wrong : f.ref.debtor ≠ c.schedule.ref.creditor) :
    c.creditorAward episode sources part start cut seen why f pay = .error .scope := by
  have ne : f.ref ≠ ⟨c.schedule.ref.contract,c.schedule.ref.duty,episode,
      c.schedule.ref.creditor,c.schedule.ref.debtor,start⟩ :=
    fun h => wrong (congrArg Ref.debtor h)
  simp [Delay.Case.creditorAward,ne,bind,Except.bind,throw,MonadExceptOf.throw]

end Obligations.Audit.BookPointLoss
