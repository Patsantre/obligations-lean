import Audit.BookFillSuccessorTotals
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)

variable (b : Nat) (d : Surety.Distribution)
variable (m : Resale Id Party) (onDay : Nat) (cut : Moment) (r : Profile)
open ClaimTransfer

structure DealFacts (Id Party : Type) where
  ban : Bool
  consent : Option (ClaimTransfer.Consent Id Party)
  form : Formality.FileFacts Id Party
  registry : Id
  third : Formality.Reliance Party Id
  received : Moment
  receipt : Id
  payment : Nat
  rival : Id
  paidOn : Moment
  toRival : Nat
  knowledge : List (Priority.Knowledge Id Party)

variable (g : DealFacts Id Party)

def titleFile : File Id Party Unit :=
  let right := (assigned p d m).history.claim
  let proposal : Proposal Id Party :=
    {id := m.deal,move := ⟨right.id,right.debtor,right.creditor,m.buyer,m.effective⟩,
     route := .agreement true true,consent := g.consent}
  {claim := right,opening := m.effective,opensBeforeEntries := true,completeThrough := cut,
   proposal := proposal,terms := {contractualRestriction := g.ban},scope := {principal := .amount m.quantity},
   payments := [⟨right.id,g.receipt,g.received,.payAllocated ⟨right.debtor,right.creditor,(),g.payment,false⟩ 0⟩]}

def admissionAt : Assessment CessionAdmissionConsistency.History Unit :=
  ⟨⟨(assignedValue d m).holderLeft - 1,g.ban,(titleFile p d m cut g).proposal.consented⟩,
    m.effective,cut,()⟩

def stageAt : Assessment (FutureAssignmentConsistency.File Id Party Unit) Unit :=
  let h := (assigned p d m).history.claim
  let exercise : ExerciseTerms := {maturity := .fixed ⟨onDay,onDay,Nat.le_refl _⟩}
  let deal : Future.Deal Id Party Unit :=
    {id := m.deal,assignor := h.creditor,assignee := m.buyer,agreed := g.form.agreed,
     description := {selection := .each,contract := some h.id},clock := .notBefore m.effective}
  ⟨⟨deal,⟨h,h.id,h.id,whenPaid p,whenPaid p,exercise,some m.paymentId⟩,
    {completeThrough := cut},some m.effective⟩,m.effective,cut,()⟩

def registryAt : Assessment (CessionRegistrationConsistency.History Id Party Unit) Unit :=
  ⟨⟨g.form,titleFile p d m cut g,g.third,g.registry⟩,g.third.acquired,cut,()⟩

abbrev Collection (Id Party : Type) (d : Surety.Distribution) :=
  Account Id Party d.remaining.surety

variable (acct : Collection Id Party d)

def turnoverAt : Assessment (AssignmentTurnoverConsistency.History Id Party Unit d.remaining.surety) Unit :=
  ⟨⟨titleFile p d m cut g,acct,[],fun _ => none⟩,g.received,cut,()⟩

def riskAt : Assessment (AssignmentRiskConsistency.History Id Party Unit) Unit :=
  let h := (assigned p d m).history.claim
  let first : Priority.Grant Id Party := ⟨m.deal,m.buyer,m.effective,(assignedValue d m).holderLeft⟩
  let other : Priority.Grant Id Party := ⟨g.rival,g.third.purchaser,g.third.acquired,0⟩
  ⟨⟨h.id,h.creditor,⟨h.debtor,g.third.purchaser,(),g.toRival,false⟩,first,[other],g.knowledge,cut⟩,
    g.paidOn,cut,()⟩

def document := g.form.fileThrough g.third.contract (titleFile p d m cut g) g.third.acquired cut

def atMove (doc : Except Formality.Problem (File Id Party Unit)) : Option (ClaimTransferConsistency.Result Party) := do
  let f ← doc.toOption
  let a ← f.onTransfer.toOption
  return ⟨a.holder,a.holderBalance,a.retained,a.otherUnapplied,a.discharged⟩

structure TitleOK : Prop where
  source : g.form.source = p.opening.loan.id
  signed : m.effective.before g.form.agreed = false
  complete : cut.before m.effective = false
  earlier : (whenPaid p).before m.effective = true
  receiptAfter : m.effective.before g.received = true
  receiptBefore : g.received.before m.delivered = true
  possible : ∀ t ∈ m.possible, g.received.before t = true
  paid : 0 < g.payment
  rivalDeal : g.rival ≠ m.deal
  rivalLater : m.effective.before g.third.acquired = true
  paymentAfter : g.paidOn.before g.third.acquired = false
  paymentLater : g.received.before g.paidOn = true
  positive : 0 < g.toRival
  registration : CessionRegistrationConsistency.model.admissible (registryAt p d m cut g)
  posted : (titleFile p d m cut g).atTime g.received = .ok acct
  risk : (AssignmentRiskConsistency.model Id Party Unit).admissible (riskAt p d m cut g)

end Obligations.Audit.BookFill
