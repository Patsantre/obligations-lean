import Audit.AssignedSlices
import Audit.SellerExecutionTests
import Audit.SellerReconciliation

namespace Obligations.Audit.SellerReconciliationTests
open SellerTests SellerSetoffTests SellerExecutionTests
open ResidualInterestTests.Actors (src)
open CoverageMultiplicity

noncomputable def check (r : FundedSeries.Register String String String)
    (xs : FundedApplications.Input String String) (a : SellerSetoff.Request String)
    (interest := 2) (mode := AssignedSetoff.Reading.sarbash2016) :=
  SellerReconciliation.audit h r [] xs src "товар" "рубль" (query interest) 12 a mode

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem single :
    check book [] request = some (.ok ⟨1000,0,300,700,700,300,300⟩) ∧
    check book [] capped = some (.ok ⟨1000,0,120,880,880,120,120⟩) ∧
    check book [] stale = some (.ok ⟨1000,0,0,1000,1000,0,0⟩) := by
  exact ⟨rfl,rfl,rfl⟩

theorem payment :
    check (paid "Т" 0) [] request = some (.ok ⟨1000,500,0,500,500,500,500⟩) ∧
    check (paid "К" 500) [] request 1 = some (.ok ⟨1000,500,300,200,200,800,800⟩) ∧
    check late [] request = some (.ok ⟨1000,500,300,200,200,800,800⟩) := by
  exact ⟨rfl,rfl,rfl⟩

theorem readings :
    check notified [letter] request = some (.ok ⟨1000,0,0,1000,1000,0,0⟩) ∧
    check notified [letter] request 2 .plenum54 = some (.ok ⟨1000,0,300,700,700,300,300⟩) := by
  exact ⟨rfl,rfl⟩

/-- Искусственное пересечение для проверки диагностики.
Эти интервалы не получены из истории уступки. -/
def overlap : List Subsidiary.Portion := [⟨0,500⟩,⟨400,700⟩]

theorem repeated :
    gross 1000 overlap = 800 ∧ net 1000 overlap = 700 ∧ excess 1000 overlap = 100 ∧
      ¬ Once 1000 overlap := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro single
  have two : hits overlap 400 = 2 := rfl
  have le := single 400 (by decide)
  omega

noncomputable def shares (r : FundedSeries.Register String String String) (a : SellerSetoff.Request String)
    (interest := 2) :=
  (SellerSetoff.run h r [] [] src "товар" "рубль" (query interest) 12 a).map fun (_,o) =>
    AssignedSlices.read (SellerBar.facts h r [] "товар" "рубль" a .sarbash2016) o

theorem allocation :
    shares book request = some (.ok ⟨⟨0,500⟩,700,0,200,500⟩) ∧
    shares book capped = some (.ok ⟨⟨0,500⟩,880,0,380,500⟩) ∧
    shares (paid "Т" 0) request = some (.ok ⟨⟨0,500⟩,500,0,0,500⟩) ∧
    shares (paid "К" 500) request 1 = some (.ok ⟨⟨0,500⟩,200,0,200,0⟩) ∧
    shares late request = some (.ok ⟨⟨0,500⟩,200,0,200,0⟩) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.SellerReconciliationTests
