import Audit.AssignedGrowth
import Audit.MixedPriceTests

namespace Obligations.Audit.AssignedGrowthTests
open MixedPriceTests
open SellerSetoffTests (request)

noncomputable def compare (p : ClaimTransfer.Denominated String Unit) (recipient : String) := do
  let notice := {request.notice with passive := p.price,recipient}
  let facts : AssignedBar.Input String Unit :=
    ⟨⟨p,request.other,request.basis,notice,[]⟩,⟨4,0⟩,⟨4,0⟩,(.sarbash2016,.unresolved)⟩
  let .ok (some r) := AssignedSetoff.assessOn p request.other request.basis notice | none
  let .ok (_,d) := p.snapshot facts.cut | none
  let .ok c := AssignedCoverage.history facts r | none
  let .ok n := AssignedCoverage.priceRead facts r | none
  return (n,r.applied,AssignedGrowth.gain facts d c)

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem buyer : compare price "Т" = some (350,300,300) := by rfl
theorem former : compare transferred "Т" = some (650,0,0) := by rfl
theorem current : compare transferred "Ф" = some (350,300,300) := by rfl

end Obligations.Audit.AssignedGrowthTests
