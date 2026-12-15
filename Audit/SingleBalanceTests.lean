import Audit.SingleBalance
import Audit.MixedPriceTests

namespace Obligations.Audit.SingleBalanceTests
open ClaimTransfer MixedPriceTests ConfirmedCoverage CoverageMultiplicity SingleBalance
open Surety (Moment)

def check (p : Denominated String Unit) (t : Moment) := do
  let a := (← p.chain.atTime t).account
  let (g,d) ← p.snapshot t
  let xs ← p.observations t g
  let book : Discharge.Book String String := {duties := [d]}
  let rest ← (book.remaining p.price.target t t).mapError (fun _ => Issue.conflict)
  return (a.byPerformance,a.byIdentity,a.remaining,rest,net 1000 (closed d.case t t),amount t g xs)

def early : Entry String (Posting String String Unit) :=
  ⟨"право","первый",⟨1,1⟩,.payAllocated ⟨"Д","К",(),100,false⟩ 0⟩

def shuffled := {price with chain := {price.chain with base := {price.chain.base with payments := [
  ⟨"право","в срок",⟨2,0⟩,.payAllocated ⟨"Д","Т",(),50,false⟩ 0⟩,
  ⟨"право","второй",⟨1,2⟩,.payAllocated ⟨"Д","К",(),100,false⟩ 0⟩,early,early]}}}

def merged := {price with chain := {price.chain with base := {price.chain.base with
  proposal := {price.chain.base.proposal with move := ⟨"право","Д","К","Д",⟨2,0⟩⟩}
  payments := [early]}}}

def returned := {price with chain := {price.chain with subsequent := [
  ⟨{id := "возврат",move := ⟨"право","Д","Т","Д",⟨3,0⟩⟩,route := .agreement true true},none⟩]}}

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem before : check shuffled ⟨1,2⟩ = .ok (200,0,800,800,200,200) := by rfl
theorem simultaneous : check shuffled ⟨2,0⟩ = .ok (250,0,750,750,250,250) := by rfl
theorem coincidence : check merged ⟨2,0⟩ = .ok (100,500,400,400,600,600) := by rfl
theorem successor : check returned ⟨4,0⟩ = .ok (350,400,250,250,750,750) := by rfl

end Obligations.Audit.SingleBalanceTests
