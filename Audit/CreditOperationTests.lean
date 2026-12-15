import Audit.CreditOperationReview
import Audit.BatchCounterCreditMix

namespace Obligations.Audit.CreditOperationTests
open CreditOperationBalance BatchCounterCreditTests
open BatchCounterExample (loan)
open BatchCounterLater (vs book rows)
open BatchCounterClosed (addRows)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def first := cash 9 50 150
def second := {first with id := "другая оплата"}
def pending := {first with happened := .pending}
def receipt : Discharge.Proof String String :=
  ⟨loan.target,first.id,"расписка",.receipt,⟨9,0⟩,⟨9,0⟩,⟨50,150⟩,.decided true ⟨9,0⟩⟩

def ledger (rs : List (CreditOperations.Row String)) (ps : List (Discharge.Proof String String) := []) :=
  addRows {book with records := rs, proofs := ps} rows

def report (b : Discharge.Book String String) := assess b loan.target ⟨9,0⟩ vs

def balanceFor (b : Discharge.Book String String) :=
  CreditOperationReview.review b loan.target ⟨9,0⟩ vs

theorem copies :
    report (ledger [first]) = .ok ⟨100,0,50,50,0,0⟩ ∧
    report (ledger [first,first]) = report (ledger [first]) ∧
    balanceFor (ledger [first,first]) = .ok (some 50) :=
  ⟨rfl,rfl,rfl⟩

theorem twoReceipts :
    report (ledger [first,second]) = .ok ⟨200,0,50,50,0,100⟩ ∧
    balanceFor (ledger [first,second]) = .ok (some 150) ∧
    credits (ledger [first,second]) = credits (ledger [first]) := ⟨rfl,rfl,rfl⟩

theorem inconsistent :
    balanceFor (ledger [first,cash 9 100 200]) = .error (.conflictingEntry first.id) := by rfl

theorem proofOnly :
    report (ledger [pending] [receipt]) = .ok ⟨0,100,50,50,0,0⟩ ∧
    balanceFor (ledger [pending] [receipt]) = .ok none ∧
    balanceFor (ledger [pending]) = .error (.factNeeded first.id) := ⟨rfl,rfl,rfl⟩

theorem mixed :
    report BatchCounterCreditMix.final = .ok ⟨100,0,25,50,25,0⟩ ∧
    balanceFor BatchCounterCreditMix.final = .ok (some 75) := ⟨rfl,rfl⟩

theorem connection : CreditOperationReview.certified BatchCounterCreditMix.final
    loan.target ⟨9,0⟩ vs :=
  (CreditOperationReview.both _ _ _ _ _ _ BatchCounterCreditMix.connected 9).1

end Obligations.Audit.CreditOperationTests
