import Audit.AssignedDelta
import Audit.MixedPriceTests

namespace Obligations.Audit.AssignedDeltaTests
open MixedPriceTests AssignedDelta
open SellerSetoffTests (request)

def independent : Discharge.Record String String :=
  ⟨price.price.target,"отдельное основание",⟨3,0⟩,.part ⟨850,950⟩,
    .decided true ⟨3,0⟩,.setoff "другое заявление"⟩

noncomputable def compare (p : ClaimTransfer.Denominated String Unit) (recipient : String)
    (records : List (Discharge.Record String String)) := do
  let notice := {request.notice with passive := p.price,recipient}
  let book := {request.other with records}
  let facts : AssignedBar.Input String Unit :=
    ⟨⟨p,book,request.basis,notice,[]⟩,⟨4,0⟩,⟨4,0⟩,(.sarbash2016,.unresolved)⟩
  let .ok (some r) := AssignedSetoff.assessOn p book request.basis notice | none
  let .ok (_,d) := p.snapshot facts.cut | none
  let .ok c := AssignedCoverage.history facts r | none
  let .ok n := AssignedCoverage.priceRead facts r | none
  return (n,r.retained + r.holderRemaining,r.applied,report facts r d c)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem buyer : compare price "Т" [] = some (350,350,300,⟨0,0,0,0,0,true⟩) := by rfl
theorem former : compare transferred "Т" [] = some (650,650,0,⟨0,0,0,0,0,true⟩) := by rfl
theorem current : compare transferred "Ф" [] = some (350,350,300,⟨0,0,0,0,0,true⟩) := by rfl
def foreignBook (rs : List (Discharge.Record String String)) := {request.other with records := rs}
def notice := {request.notice with passive := transferred.price,recipient := "Ф"}

theorem extra : AssignedSetoff.assessOn transferred (foreignBook [independent]) request.basis notice =
    .error .scope := by rfl
theorem copied : AssignedSetoff.assessOn transferred (foreignBook [independent,independent])
    request.basis notice = .error .scope := by rfl

open JournalDelta
theorem overlapping : loss 10 [⟨0,3⟩] [⟨0,8⟩] [⟨2,6⟩,⟨4,9⟩,⟨10,12⟩] = 6 := by rfl
theorem outside : other 10 [⟨0,3⟩] [⟨0,8⟩] [⟨2,6⟩] = 2 := by rfl

end Obligations.Audit.AssignedDeltaTests
