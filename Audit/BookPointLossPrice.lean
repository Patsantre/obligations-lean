import Audit.BookPointClaimsTerms
import Obligations.DamageSources
import Obligations.CoverDamages
import Obligations.InterestTerms
namespace Obligations.Audit.BookPointLoss
open Damages
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {K P A : Type} [DecidableEq K] [DecidableEq P]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem price (m : Market K) (place : K) (day : Nat) (basis : PriceBasis)
    (u : Moment) (h : m.special = some (basis,place,day)) :
    m.basis u = .ok (place,day) ↔ day ≤ u.day := by
  by_cases e : u.day < day <;> simp [Market.basis,h,e,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] <;> omega

def date (d : Nat) : Moment := ⟨d,1⟩
def yes := Evidence.decided true (date 1)
def no := Evidence.decided false (date 1)
def stop : Restraint Nat Nat Nat :=
  {contract := 1,id := 2,duty := ⟨3,4,.refrain 5⟩,start := date 1,
   completeThrough := date 12,canEnjoin := yes,
   threats := [⟨1,3,5,date 3,some (date 6),yes⟩]}

theorem threat :
    stop.injunction (date 2) (date 12) = .ok none ∧
    stop.injunction (date 3) (date 12) = .ok (some stop.duty) ∧
    stop.injunction (date 6) (date 12) = .ok none := by exact ⟨rfl,rfl,rfl⟩

theorem repeated (f : File K P) (b : Breach K P) (id : K)
    (e : Cover.Ending K P) (l : Cover.Lot K) (p : Cover.Prices K P) (m : Cover.Method)
    (cut seen : Moment) (pay : K → Nat → A) (dup : f.heads.any (·.id == id) = true) :
    Cover.award f b id e l p m cut seen pay = .error .scope := by
  simp [Cover.award,dup,throw,MonadExceptOf.throw,bind,Except.bind]

theorem compound (t : DefaultInterest.CompoundTerms K P) (u : Moment)
    (id : K) (both : Evidence) (h : t.basis = .agreement id both) :
    t.allowed t.ref u = .ok true ↔
      t.applicable.atTime u = some true ∧ both.atTime u = some true := by
  cases a : t.applicable.atTime u <;> cases b : both.atTime u
  all_goals try rename_i x; cases x
  all_goals try rename_i x; cases x
  all_goals simp [DefaultInterest.CompoundTerms.allowed,h,a,b,bind,Except.bind,pure,Except.pure,
      throw,MonadExceptOf.throw]

end Obligations.Audit.BookPointLoss
