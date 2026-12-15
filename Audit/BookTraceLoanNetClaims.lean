import Audit.BookTraceLoanNetFold
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Net
open Surety BookBands Linked
variable (l : Loan String Party) (day : Nat) (m : Moment) (bs : List Tranche)

variable (d : DemandFacts)

open Lean in
elab "netValidate%" : term => do
  let n := Name.num `_private.Obligations.SuretyLifecycle 0 ++ `Obligations.Surety.Lifecycle.Loan.validate
  return mkConst n

def checkLoan : Except Problem Unit := netValidate% l

def assess (net : Amounts) :=
  let p := l.succession.atDay l.originalDebtor day
  let t := {l.terms with debtor := p.debtor}
  let journal := l.ledger.map Posting.receipt
  let paid := received journal day (fun r => r.debt = l.key && r.part = .interest)
  let debt : Debt String Party := ⟨l.key,p.debtor,l.creditor,net.principal,{interest := net.interest + paid},d⟩
  (t.amount day [debt] journal none none).mapError Problem.surety

def finish (r : Acc) : Except Problem (Outcome Party) := do
  let p := l.succession.atDay l.originalDebtor day
  let liquidated := match l.endEvent with | .debtorLiquidated cut => decide (cut.day ≤ day) | _ => false
  let mainClaim := if liquidated then none else
    Money.paymentDuty p.debtor l.creditor id (p.estateCap.elim r.2.1 (min r.2.1))
  if p.standing != .continues then return ⟨mainClaim,none,0,p.standing⟩
  let known ← assess l day d r.1
  let high ← if r.2.2 = r.1 then pure known else assess l day d r.2.2
  return ⟨mainClaim,Money.paymentDuty l.terms.surety l.creditor id known,high-known,p.standing⟩

def zero : Acc := ⟨⟨0,0⟩,0,⟨0,0⟩⟩

theorem claims_impl : l.claims day d = (do
    checkLoan l
    let r ← scanSlices l day l.tranches zero
    finish l day d r) := by
  rfl
end Net

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
