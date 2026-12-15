import Audit.PriceBalance
import Audit.PriceMaxima
import Audit.MixedPriceTests
import Audit.CoverageMultiplicity

namespace Obligations.Audit.PriceStepsTests
open ClaimTransfer PriceMaxima ConfirmedCoverage CoverageMultiplicity MixedPriceTests
open Surety (Moment)

def check (c : Denominated String Unit) (t : Moment) := do
  let (g,d) ← c.snapshot t
  let xs ← c.observations t g
  return (net 1000 (closed d.case t t),net 1000 (summaryParts t (c.scope g) xs))

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem before : check price ⟨1,1⟩ = .ok (200,200) := by rfl
theorem split : check price ⟨2,1⟩ = .ok (250,250) := by rfl
theorem resale : check transferred ⟨4,0⟩ = .ok (350,350) := by rfl

def repeated : List PricePoint :=
  [⟨.prior,"a",⟨1,1⟩,5⟩,⟨.prior,"b",⟨1,2⟩,5⟩,⟨.prior,"c",⟨1,3⟩,3⟩,⟨.prior,"d",⟨1,4⟩,8⟩]

def posted := (price.render ⟨4,0⟩ none repeated).map (·.part)

theorem duplicate : (posted.length,gross 1000 posted,net 1000 posted,
    net 1000 (summaryParts ⟨4,0⟩ ⟨0,1000⟩ repeated)) = (2,10,8,8) := by rfl

def overlap : List PricePoint :=
  [⟨.acquired,"a",⟨1,1⟩,6⟩,⟨.identity,"b",⟨1,2⟩,5⟩,⟨.identity,"c",⟨2,0⟩,10⟩]

theorem suffix : net 20 (summaryParts ⟨1,2⟩ ⟨5,15⟩ overlap) = 10 := by rfl
theorem future : net 20 (summaryParts ⟨1,1⟩ ⟨5,15⟩ overlap) = 6 := by rfl

def outside : List PricePoint := [⟨.acquired,"a",⟨1,1⟩,12⟩]

theorem boundary :
    (net 20 (summaryParts ⟨1,1⟩ ⟨5,15⟩ outside),
      PriceBalance.total ⟨1,1⟩ ⟨5,15⟩ outside) = (12,10) := by rfl

end Obligations.Audit.PriceStepsTests
