import Audit.BatchTitleBook
import Audit.BatchHandoverTests

namespace Obligations.Audit.BatchTitleTests
open Consistency Composition BatchTimeline BatchPayments BatchTitleBook
open BatchHandoverTests
open BatchTimelineTests (answer updated fresh)
open BatchLiabilityTests (seen notices)
open BatchTimingTests (standard)
open BatchSettlementTests (input)
open BatchFieldTests (one)
open ClaimTransferConsistency (credited)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def later (xs : List Nat) (k : String) := if k = "наличные" then xs else []
def ledger (xs : List Nat) :=
  book (later xs) plan (BatchWires.unique docs) [answer,result]

theorem stages :
    sum Row.remaining (ledger []) = 750 ∧ sum Row.extinguished (ledger []) = 600 ∧
    sum Row.remaining (ledger [400]) = 350 ∧ sum Row.extinguished (ledger [400]) = 1000 ∧
    sum Row.remaining (ledger [400,500]) = 0 ∧ sum Row.extinguished (ledger [400,500]) = 1350 ∧
    sum Row.excess (ledger [400,500]) = 150 ∧ sum Row.repaid (ledger [400,500]) = 750 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem history : ∃ x, Witness mixed input ([answer,result],x) ∧
    (∀ xs, reconciled (later xs) plan docs input [answer,result] x) ∧
    BatchCash.total x.1.ledger.book = BatchCash.total input.history.1 + 1350 := by
  obtain ⟨x,_,w,_⟩ := combined
  have all := fun xs => BatchTitleBook.agree (later xs) plan standard seen .sarbash fresh one
    docs input [answer,result] x w
  refine ⟨x,w,all,?_⟩
  have balance := (all [400]).2.2.1
  change _ = _ + sum Row.extinguished (ledger [400]) + sum Row.remaining (ledger [400]) at balance
  rw [stages.2.2.1,stages.2.2.2.1,Nat.add_assoc] at balance
  exact balance

theorem separate :
    let v := cash.history.toFile
    ∃ a, (ThirdPartyTitle.ledger v).atTime (ThirdPartyReceipt.effective v) = .ok a ∧
      let z := credited a [(false,400),(true,100),(false,500)]
      z.holder = "плательщик" ∧ z.holderBalance = 0 ∧ z.retained = 150 ∧
      z.discharged = 850 ∧ z.otherUnapplied = 150 := by
  obtain ⟨_,_,all,_⟩ := history
  have h : evidence (later []) notices updated "наличные" result (.cash cash) :=
    (all []).1.2.1
  obtain ⟨o,w,split,_⟩ := h
  have acq : o.money.third.acquiredPrincipal = 750 := w.2.2.2.2.1
  have sell : o.money.third.sellerPrincipal = 250 := w.2.2.2.1
  obtain ⟨a,run,_,_,_,_,s⟩ := split.2.2.2 (by rw [acq]; decide)
  obtain ⟨holder,left,right,dis,excess,_⟩ := s [(false,400),(true,100),(false,500)]
  rw [acq] at left
  rw [sell] at right
  rw [acq,sell] at dis
  have paid : (credited a [(false,400),(true,100),(false,500)]).discharged = 850 := dis
  rw [paid] at excess
  change 850 + _ = 900 + 100 at excess
  exact ⟨a,run,holder,left,right,paid,Nat.add_left_cancel excess⟩

end Obligations.Audit.BatchTitleTests
