import Audit.BookFillReceiptTests
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)

variable (b : Nat) (d : Surety.Distribution)

structure Resale (Id Party : Type) where
  paymentId : Id
  receiptId : Id
  deal : Id
  buyer : Party
  effective : Moment
  quantity : Nat
  delivered : Moment
  proved : Bool
  elapsed : Bool
  arisen : Moment
  possible : List Moment

variable (m : Resale Id Party)
def financeRoot : Paragraph := ⟨.succession,5⟩
def resaleRoot : Paragraph := ⟨.succession,0⟩
def letterRoot : Paragraph := ⟨.succession,3⟩
def defenceRoot : Paragraph := ⟨.succession,4⟩

def financed : Assessment (StatutoryFundingConsistency.Payment Id Party Unit) Unit :=
  let f := p.opening
  let t := whenPaid p
  let proposal : ClaimTransfer.Proposal Id Party :=
    {id := m.paymentId,move := ⟨f.loan.id,f.loan.debtor,f.loan.creditor,f.terms.surety,t⟩,
     route := .byLaw .suretyPayment true}
  ⟨⟨proposal,f.terms.id,m.receiptId,(),p.suretyPayment.amount,
    some (min p.suretyPayment.amount b),principal p⟩,t,t,()⟩

def assigned : Assessment (ClaimTransferConsistency.History Id Party Unit) Unit :=
  let f := p.opening
  let right : ClaimTransfer.Claim Id Party Unit :=
    ⟨f.loan.id,f.loan.debtor,f.terms.surety,(),d.remaining.surety,true,.ordinary⟩
  ⟨⟨right,m.deal,m.buyer,m.effective,m.quantity,[]⟩,m.effective,m.effective,()⟩

def letter : Assessment (AssignmentNoticeConsistency.History Id Party) Unit :=
  ⟨⟨p.opening.terms.surety,[],⟨m.deal,m.buyer,true,true,m.proved,m.elapsed⟩,[]⟩,
    m.delivered,m.delivered,()⟩

def objection (cut : Moment) : Assessment TransferredDefenceConsistency.History Unit :=
  ⟨⟨m.arisen,[m.delivered],m.delivered :: m.possible⟩,cut,cut,()⟩

structure ResaleOK (onDay : Nat) (cut : Moment) : Prop where
  cash : p.suretyPayment.amount ≠ 0
  fresh : m.paymentId ≠ m.deal
  positive : 0 < d.remaining.surety
  portion : 0 < m.quantity
  distinct : m.buyer ≠ p.opening.terms.surety
  external : m.buyer ≠ p.opening.loan.debtor
  separate : p.opening.terms.surety ≠ p.opening.loan.debtor
  after : (Moment.mk onDay 0).before m.effective = true
  notified : m.delivered.before m.effective = false
  prior : m.delivered.before cut = true
  known : cut.before m.arisen = false
  dates : ∀ t ∈ m.possible, t.before m.effective = false ∧ m.delivered.before t = false

inductive SuccessorKey where | payment | assignment | advice | defence

def SuccessorValue (Id Party : Type) : SuccessorKey → Type
  | .payment => Except ClaimTransfer.Statutory.Problem (Nat × Nat)
  | .assignment => ClaimTransferConsistency.Result Party
  | .advice => ClaimTransfer.Advice Id Party
  | .defence => Except ClaimTransfer.Defences.Problem Bool

abbrev LedgerIV (Id Party : Type) := (k : SuccessorKey) → SuccessorValue Id Party k

def successorValue (Id Party : Type) (V : X → Type) : SuccessorKey ⊕ X → Type
  | .inl k => SuccessorValue Id Party k
  | .inr k => V k

abbrev ivFields (Id Party : Type) (V : X → Type) := saleFields Id Party (successorValue Id Party V)

end Obligations.Audit.BookFill
