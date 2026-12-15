import Audit.SetoffTargetBalance
import Audit.SellerExecution
import Audit.SellerSetoffTests
import Audit.AssignedExecution

namespace Obligations.Audit.SellerExecutionTests
open SellerSetoff SellerTests SellerSetoffTests
open ResidualInterestTests.Actors (src)
open AssignedSetoff (Reading)
open AssignedExecution

noncomputable def balances (r : FundedSeries.Register String String String)
    (xs : FundedApplications.Input String String) (a : Request String)
    (mode := Reading.sarbash2016) := do
  let (_,o) ← SellerSetoff.run h r [] xs src "товар" "рубль" (query 2) 12 a mode
  let l := o.ledger
  let .ok passive := l.remaining a.notice.passive.target r.through | none
  let .ok active := l.remaining a.notice.active.target r.through | none
  return (o.holder,o.applied,o.holderRemaining,o.retained,passive,active)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem positive :
    balances book [] request = some ("Т",300,200,500,700,0) := by rfl

theorem interpretations :
    balances notified [letter] request = some ("Т",0,500,500,1000,300) ∧
    balances notified [letter] request .plenum54 = some ("Т",300,200,500,700,0) := by
  exact ⟨rfl,rfl⟩

theorem reassessment :
    balances book [] barred = some ("Т",0,500,500,1000,300) ∧
    balances book [] stale = some ("Т",0,500,500,1000,300) ∧
    balances book [] {request with other := stale.other} = some ("Т",300,200,500,700,0) := by
  exact ⟨rfl,rfl,rfl⟩

theorem prior :
    balances (paid "Т" 0) [] request = some ("Т",0,0,500,500,300) ∧
    balances book [] {request with notice := {request.notice with recipient := "К"}} =
      some ("Т",0,500,500,1000,300) := by
  exact ⟨rfl,rfl⟩

theorem supported :
    ∃ u o v, SellerExecution.Shared h book [] [] src "товар" "рубль" (query 2) 12 request
      .sarbash2016 u o v ∧ o.applied = 300 ∧
      ∃ d, ∃ m : Setoff.Notice String, restored file d ∧ m.recipient = "Т" ∧ m.declarant = "Д" ∧
        m.id = "зачёт" ∧ Consistency.Composition.Witness (HeldPosting.model (some "Т"))
          (sent file d m) o.ledger := by
  have ok := results.1
  unfold trial at ok
  cases e : SellerSetoff.run h book [] [] src "товар" "рубль" (query 2) 12 request .sarbash2016 with
  | none => rw [e] at ok; contradiction
  | some pair =>
    obtain ⟨u,o⟩ := pair
    rw [e] at ok
    have amt : o.applied = 300 := congrArg (fun z => z.2.2.2.1) (Option.some.inj ok)
    obtain ⟨v,joint⟩ := (SellerExecution.common_result ..).mp e
    have valid : shared file o := joint.2.2.1
    obtain ⟨d,snap,_,address,m,part,_,w⟩ := AssignedExecution.positive file o valid (by omega)
    obtain ⟨id,recipient,declarant,_⟩ := same_notice _ _ part
    rw [← address] at w
    exact ⟨u,o,v,joint,amt,d,m,snap,recipient,declarant,id,w⟩

def capped := {request with notice := {request.notice with limit := some 120}}

noncomputable def targets (a : Request String) := do
  let (_,o) ← SellerSetoff.run h book [] [] src "товар" "рубль" (query 2) 12 a
  let n := a.notice
  return (SetoffTargetBalance.postedTo o.ledger n.id n.active.target,
    SetoffTargetBalance.postedTo o.ledger n.id n.passive.target,
    SetoffTargetBalance.elsewhere o.ledger n.id n.active.target n.passive.target)

theorem restricted :
    balances book [] capped = some ("Т",120,380,500,880,180) ∧
    targets capped = some (120,120,0) ∧ targets request = some (300,300,0) ∧
    targets stale = some (0,0,0) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.SellerExecutionTests
