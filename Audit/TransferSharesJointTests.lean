import Audit.TransferSharesClaims
import Audit.TransferSharesTests

namespace Obligations.Audit.TransferSharesJointTests
open TransferSharesJoint TransferSharesTests TransferContinuationTests
open TransferContestTests TransferRevisionTests ClaimTransfer
open FormationTests (sale)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def request (k : TransferReplay.Case String) (x : Option Nat) : Request String :=
  ⟨k,closed,closed,resale "Б",pick x,
    fun who => ⟨True,True,who = "фонд"⟩,fun _ => .periodExpires⟩

def staggered :=
  {twice with contest := {twice.contest with
    facts := [seller,{notice with fromTime := disclosed, provedOn := closed}] }}

def badDates :=
  let k := dispute 1 []
  let v : TransferDelta.Wire String :=
    {bank with event := .pay ⟨sale.buyer,"агент","RUB",2,false⟩}
  {k with contest := {k.contest with
    offers := offer "ещё" "агент" ⟨0,0⟩ ⟨9,3⟩ :: k.contest.offers
    original := [paidBank,v,TransferTraceTests.first]
    evidence := [{evidence 0 with knownOn := paid},
      {evidence 1 with receipt := v.id,knownOn := disclosed,recipient := "агент",otherDeal := "ещё"}]
    facts := {knowledge "агент" .knew with fromTime := disclosed,provedOn := decision} :: k.contest.facts}}

def summaryAt (q : Request String) :=
  (evaluate q).map fun out =>
    (out.book.result.retained,out.book.result.acquired,
      out.risks.map fun pair => (pair.1,pair.2.amountPaid,pair.2.assignorBears,pair.2.recipientBears))

theorem choices :
    summaryAt (request (dispute 1 []) (some 0)) = .ok (1,0,[(bank.id,2,true,true)]) ∧
    summaryAt (request (dispute 1 []) (some 1)) = .ok (0,1,[(bank.id,2,true,true)]) := by
  refine ⟨?_,?_⟩ <;> rfl

theorem repeated :
    summaryAt (request staggered (some 0)) =
      .ok (0,0,[(bank.id,2,true,false),(lastBank.id,2,true,true)]) ∧
    summaryAt (request staggered (some 1)) =
      .ok (0,0,[(bank.id,2,true,false),(lastBank.id,2,true,true)]) := by
  refine ⟨?_,?_⟩ <;> rfl

theorem gap : summaryAt (request badDates (some 0)) = .error (.incomplete [bank.id]) := by rfl

def splitBook : TransferShares.Answer String :=
  ⟨⟨grant,⟨2,3,0,0⟩,[]⟩,⟨"фонд","Б",1,1,3,0⟩,[⟨bank.id,2,0,0,0⟩]⟩
def splitHistory := prepare (request (dispute 0 []) none) splitBook

theorem both : certified splitHistory (result splitHistory) := by
  have acc : accepted splitHistory := by unfold accepted; rfl
  have good : check splitHistory = true := by rfl
  exact ⟨acc,realize _ _ ⟨rfl,rfl,rfl,acc⟩ good⟩

def asks (who : String) (n : Nat) : Prop :=
  (result splitHistory).demand who ⟨who,sale.buyer,.perform n⟩

theorem defences : asks "Б" 1 ∧ ¬ asks "фонд" 1 ∧ ¬ asks "Б" 2 := by
  unfold asks
  rw [demand_iff _ _ both,demand_iff _ _ both,demand_iff _ _ both]
  change (1 ≠ 0 ∧ "Б" = "Б" ∧ sale.buyer = sale.buyer ∧
    Content.perform 1 = .perform 1 ∧ True ∧ ¬ (True ∧ "Б" = "фонд")) ∧
    ¬ (1 ≠ 0 ∧ "фонд" = "фонд" ∧ sale.buyer = sale.buyer ∧
      Content.perform 1 = .perform 1 ∧ True ∧ ¬ (True ∧ "фонд" = "фонд")) ∧
    ¬ (1 ≠ 0 ∧ "Б" = "Б" ∧ sale.buyer = sale.buyer ∧
      Content.perform 2 = .perform 1 ∧ True ∧ ¬ (True ∧ "Б" = "фонд"))
  simp
  decide

end Obligations.Audit.TransferSharesJointTests
