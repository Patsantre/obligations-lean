import Audit.AssignedSlices
import Audit.SellerSetoffTests

namespace Obligations.Audit.MixedPriceTests
open SellerSetoffTests (request)

def price : ClaimTransfer.Denominated String Unit where
  contract := "поставка"
  duty := "товар"
  dueDay := 1
  subject := .money "рубль"
  chain := {base := {
    claim := ⟨"право","Д","К",(),1000,true,.ordinary⟩
    opening := ⟨1,0⟩
    completeThrough := ⟨4,0⟩
    proposal := {id := "первая",move := ⟨"право","Д","К","Т",⟨2,0⟩⟩,route := .agreement true true}
    scope := {principal := .amount 500}
    payments := [
      ⟨"право","до",⟨1,1⟩,.payAllocated ⟨"Д","К",(),200,false⟩ 0⟩,
      ⟨"право","продавцу",⟨2,1⟩,.payAllocated ⟨"Д","К",(),50,false⟩ 50⟩,
      ⟨"право","приобретателю",⟨2,2⟩,.payAllocated ⟨"Д","Т",(),100,false⟩ 0⟩]}}

def transferred := {price with chain := {price.chain with subsequent := [
  ⟨{id := "вторая",move := ⟨"право","Д","Т","Ф",⟨3,0⟩⟩,route := .agreement true true},none⟩]}}

noncomputable def compare (p : ClaimTransfer.Denominated String Unit) (recipient : String) := do
  let notice := {request.notice with passive := p.price,recipient}
  let facts : AssignedBar.Input String Unit :=
    ⟨⟨p,request.other,request.basis,notice,[]⟩,⟨4,0⟩,⟨4,0⟩,(.sarbash2016,.unresolved)⟩
  let .ok (some r) := AssignedSetoff.assessOn p request.other request.basis notice | none
  let .ok s := AssignedSlices.read facts r | none
  let .ok z := AssignedReconciliation.inspect facts r | none
  return (s,z)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem allocation :
    compare price "Т" = some (⟨⟨200,700⟩,350,0,100,250⟩,⟨1000,350,300,350,350,650,650⟩) := by rfl

theorem resale :
    compare transferred "Ф" = some (⟨⟨200,700⟩,350,0,100,250⟩,⟨1000,350,300,350,350,650,650⟩) := by rfl

theorem former :
    compare transferred "Т" = some (⟨⟨200,700⟩,650,0,400,250⟩,⟨1000,350,0,650,650,350,350⟩) := by rfl

end Obligations.Audit.MixedPriceTests
