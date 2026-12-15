import Audit.BookPartRegisterComplete
import Audit.BookReceiveRegisterEvents
namespace Obligations.Audit.BookReceiveRegister
open ProperRecipient RecipientPayment RecipientConsistency BookReceipt
open Consistency Composition BookFill.ChargeTests
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open BookFill BookChoiceGroups BookReadings
local notation "T" => Terms.mk none IndependentGuarantee.AssignmentClause.prohibited

def paid (x : bundle.values) : RecipientConsistency.Outcome := x (.inr .recipient)
def fits (v : Version) :=
  decide (v.route.cash = ⟨2,1500⟩) && decide ((entry v 3).shown = 1000)

def report (v : Version) (x : bundle.values) (r : Nat → Entry) :=
  v.route.cash = counter.cash.handover.cash ∧
  Witness recipient (BookReceipt.view (context v) v.route 3) (paid x) ∧
  ∀ d, explains v d (r d)

theorem linked (ns : BookChoiceGroups.Case) (x : bundle.values)
    (h : bundle.solved T sarbash (rows ns) x) :
    (paid x).credited = 1000 ∧
    (paid x).designated.principal = (x (.inr .payer)).sellerPrincipal ∧
    (paid x).credited = (x (.inr .payer)).acquiredPrincipal ∧
    paid x = BookReceipt.result (original (fileAt counter)) (cashRoute counter) 3 := by
  have sol : Block.solved T sarbash (tillBlock counter) (tillSource counter)
      (fun i => x (.inr i)) := fun i => h (.inr i)
  obtain ⟨⟨os,e,all⟩,claim,_,balance⟩ := cash_exact _ sol
  exact ⟨(counter_test _ sol).1,balance,claim,e.symm.trans ((read_day ..).mp (all 3).1)⟩

theorem reportExact (ns : BookChoiceGroups.Case) (x : bundle.values)
    (h : bundle.solved T sarbash (rows ns) x) (v : Version) (r : Nat → Entry) :
    report v x r ↔ fits v = true ∧ r = entry v := by
  obtain ⟨cr,_,_,e⟩ := linked ns x h
  have cash : counter.cash.handover.cash = ⟨2,1500⟩ := rfl
  simp only [report,cash,read_day,explainsExact,fits,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨c,k,all⟩
    rw [k] at cr
    exact ⟨⟨c,cr⟩,funext all⟩
  rintro ⟨⟨c,k⟩,rfl⟩
  refine ⟨c,?_,fun _ => rfl⟩
  rw [e]
  change credit v.route 3 (tender v) = 1000 at k
  have off : decide (3 < v.route.cash.day) = false := by rw [c]; rfl
  unfold BookReceipt.result
  rw [off,k]
  rfl

end Obligations.Audit.BookReceiveRegister
