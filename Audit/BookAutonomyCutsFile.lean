import Audit.BookPromiseCutsComplete
import Audit.BookAutonomyTests
namespace Obligations.Audit.BookAutonomyCuts
open IndependentGuarantee IndependentGuarantee.Independence BookPromiseCuts
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def price : Terms Nat Nat where
  id := 100
  kind := .bankGuarantee
  issued := 1
  originalBeneficiary := some 0
  principal := 1
  beneficiary := 0
  guarantor := 2
  secured := 1
  subject := .money 7
  quantity := .subtract (.fixed 25) (.observed 9)
  validity := {expiry := .dated 30}
  callEvent := 11

def refund : Terms Nat Nat := {price with id := 101, originalBeneficiary := some 1, principal := 0, beneficiary := 1}
def transaction : Supply Nat Nat Nat := ⟨1,7,BookSynallagma.sale,BookExchangeCuts.full,[],15⟩
def request (g : Terms Nat Nat) (n : Nat) : Demand Nat Nat :=
  ⟨17,g.id,g.beneficiary,2,.money 7,11,n,14⟩
def dataAt (x : Nat) : Case Nat Nat := {sentOn := some 1, observed := BookPromise.fill unknown x}
def obligation (g : Terms Nat Nat) (v : Nat) :=
  Money.paymentDuty 2 g.beneficiary (Transfer.mk (.money 7)) v

theorem reviewed : (indexed .bank).review = .ok (.independent price) := rfl

theorem directions (x : Nat) (source : Nat → Option SupplyMeasure) :
    transaction.caseFor price (dataAt x) source = .error .differentInstrument ∧
    transaction.caseFor refund (dataAt x) (fun _ => none) = .ok (dataAt x) := ⟨rfl,rfl⟩

def tailResult (v : Exposure) : Except Issue (Option Exposure) := do
  if 0 < v.onDemand && ([] : List (Option Bool)).contains none then throw .conditionEvidence
  return some v

theorem tailEq (v : Exposure) : tailResult v = .ok (some v) := by
  simp [tailResult,pure,Except.pure,bind,Except.bind]

theorem payment (x n : Nat) :
    price.claim (dataAt x) (request price n) 15 = .ok (obligation price (min (25-x) n)) ∧
    refund.claim (dataAt x) (request refund n) 15 = .ok (obligation refund (min (25-x) n)) := by
  have a : price.exposure (dataAt x) (request price n) 15 = tailResult (netExposure (25-x) 0 0 n) := rfl
  have b : refund.exposure (dataAt x) (request refund n) 15 = tailResult (netExposure (25-x) 0 0 n) := rfl
  unfold Terms.claim
  rw [a,b,tailEq]
  exact ⟨rfl,rfl⟩

end Obligations.Audit.BookAutonomyCuts
