import Audit.BookOrderRivalCase
import Audit.BookOrderRivalFinal
import Audit.BookOrderCompetitionTests
import Audit.BookFillPriorityTests
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Rival
open ChargeTests BookSanctionTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def base : Case String := ⟨limited,splitSale,provedIV,5,endDate,enteredIV⟩
def report (n : Nat) : Report String :=
  ⟨⟨primary base,"Ф",150,true,false⟩,500-n,100+n,0⟩
def proofAt (n : Nat) : BookFill.Review String := ⟨"платёж Ф",450,400,[ruling n]⟩

variable (delta : Observed) (f : Policy String)
local notation "DS" => sample delta true true
local notation "J" => Archive.journal (eventFile policy delta true true)

theorem src : source DS f () = base := by
  let b := (applyPolicy (fun i => (DS i).trial) f ()).book
  have p : b.p = limited := Eq.refl limited
  have t : b.cut = endDate := Eq.refl endDate
  have dat : (DS ()).data = reportAt true := Eq.refl (reportAt true)
  have gr : (DS ()).gross = 1200 := Eq.refl 1200
  have m : (DS ()).deal = provedIV := Eq.refl provedIV
  have g : (DS ()).facts = enteredIV := Eq.refl enteredIV
  unfold source
  dsimp only
  rw [p,t,dat,gr,m,g]
  rfl

theorem aligned_example : aligned DS f := by
  intro i
  cases i
  rw [src delta f]
  exact certified_risk policy delta true true 100 .deathFirst (.inr (.inr rfl)) checked
    _ (selection (ctx policy) checked (f (courtId (ctx policy)))).1

theorem example105 : whole DS f one [()] (fun _ => proofAt 150)
    (fun _ => report 150) (fun _ => continued) := by
  apply (path105 DS f one [()] (fun _ => enteredIV) _ _ _ (sample_filed delta true true f)
    (by intro i; cases i; simp) (by intro i; cases i; rfl) (aligned_example delta f)).mp
  rfl

end Rival
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
