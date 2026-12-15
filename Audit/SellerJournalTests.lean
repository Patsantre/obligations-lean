import Audit.SellerJournal
import Audit.SellerSetoffTests

namespace Obligations.Audit.SellerJournalTests
open SellerTests SellerSetoffTests
open ResidualInterestTests.Actors (src)
open JournalIntervals

def missing (o : AssignedSetoff.Result String) : AssignedSetoff.Result String :=
  {o with ledger := {o.ledger with book := {o.ledger.book with records := []}},withinShare := o.withinShare}

noncomputable def check (r : FundedSeries.Register String String String)
    (xs : FundedApplications.Input String String) (mode := AssignedSetoff.Reading.sarbash2016) := do
  let f := SellerBar.facts h r xs "товар" "рубль" request mode
  let (_,o) ← SellerSetoff.run h r [] xs src "товар" "рубль" (query 2) 12 request mode
  let .ok (some g,d) := f.history.price.snapshot f.cut | none
  let .ok s := AssignedSlices.read f o | none
  return (o.applied,s.before,s.holder,s.retained,AssignedPortions.confined o g,
    JournalAudit.verdict f o d,JournalAudit.verdict f (missing o) d)

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem buyer : check book [] = some (300,0,200,500,true,some true,none) := by rfl
theorem author : check notified [letter] = some (0,0,500,500,true,some true,some true) := by rfl
theorem later : check notified [letter] .plenum54 = some (300,0,200,500,true,some true,none) := by rfl

theorem touching : disjoint 1000000000 [⟨0,500000000⟩,⟨500000000,1000000000⟩] = true := by rfl
theorem duplicate : disjoint 100 [⟨9,30⟩,⟨9,30⟩] = false := by rfl
theorem sharedUnit : separate 100 [⟨20,30⟩] [⟨29,70⟩] = false := by rfl
theorem empty : separate 100 [⟨42,42⟩] [⟨30,60⟩] = true := by rfl
theorem clipped : separate 100 [⟨90,150⟩] [⟨100,160⟩] = true := by rfl

noncomputable def clippedRequest (lo hi : Nat) := do
  let a := {request with notice := {request.notice with passive :=
    {request.notice.passive with extent := .part ⟨lo,hi⟩}}}
  let f := SellerBar.facts h book [] "товар" "рубль" a .sarbash2016
  let (_,o) ← SellerSetoff.run h book [] [] src "товар" "рубль" (query 2) 12 a .sarbash2016
  let s ← CoveredStatement.report f o
  return (o.applied,s.before,s.holder,s.retained,s.total)

theorem crossing : clippedRequest 400 700 = some (100,0,400,500,900) := by rfl
theorem outside : clippedRequest 500 700 = some (0,0,500,500,1000) := by rfl
theorem lastUnit : clippedRequest 499 500 = some (1,0,499,500,999) := by rfl

end Obligations.Audit.SellerJournalTests
