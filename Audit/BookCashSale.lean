import Audit.BookCashFixed
import Audit.CessionAdmissionConsistency
import Audit.FutureAssignmentConsistency
import Audit.CessionRegistrationConsistency

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {K P I B L Q R : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D K P)
variable (ev : List (Attribution K P)) (qs : List (Observation P)) (ds : List Demand)
open ClaimTransfer
open ClaimTransfer.Formality

structure Sale (K P : Type) where
  id : K
  buyer : P
  arose : Moment
  notBefore : Moment
  ban : Bool
  consent : Option (Consent K P)
  facts : FileFacts K P
  reliance : Reliance P K
  registry : K

variable (c : Sale K P)

def soldClaim : Claim K P Unit :=
  let f := FundedSeries.receipt (history g p a) r
  {(ThirdPartyTitle.ledger f).claim with creditor := p.payer, quantity := ThirdPartyReceipt.principalPaid f}

def available := ThirdPartyReceipt.effective (FundedSeries.receipt (history g p a) r)

def saleTime := Future.later (available g p a r) (Future.later c.facts.agreed c.notBefore)

def resale : NextTransfer K P :=
  let t := saleTime g p a r c
  {proposal := {id := c.id,move := ⟨(s.contract p.tender.contract).id,s.buyer,p.payer,c.buyer,t⟩,
                route := .agreement true true,consent := c.consent},
   terms := some {contractualRestriction := c.ban}}

def saleFile : File K P Unit :=
  let n := resale g p a r c
  {claim := soldClaim g p a r,opening := available g p a r,opensBeforeEntries := true,
   completeThrough := r.through,proposal := n.proposal,terms := n.terms.getD {}}

def regCase : Assessment (CessionRegistrationConsistency.History K P Unit) Unit :=
  ⟨⟨c.facts,saleFile g p a r c,c.reliance,c.registry⟩,c.reliance.acquired,r.through,()⟩

def futureCase (t : Moment) : Assessment (FutureAssignmentConsistency.File K P Unit) Unit :=
  let right := soldClaim g p a r
  let due := (s.contract p.tender.contract).dueDay
  let exercise : ExerciseTerms := {maturity := .fixed ⟨due,due,Nat.le_refl _⟩}
  let deal : Future.Deal K P Unit :=
    {id := c.id,assignor := p.payer,assignee := c.buyer,agreed := c.facts.agreed,
     description := {selection := .each,contract := some right.id},clock := .notBefore c.notBefore}
  ⟨⟨deal,⟨right,right.id,right.id,c.arose,available g p a r,exercise,some p.eventId⟩,
    {completeThrough := r.through},some c.notBefore⟩,t,r.through,()⟩

def banCase : Assessment CessionAdmissionConsistency.History Unit :=
  ⟨⟨(soldClaim g p a r).quantity - 1,c.ban,(resale g p a r c).proposal.consented⟩,
    saleTime g p a r c,r.through,()⟩

def scope :=
  c.buyer ≠ p.payer ∧ c.buyer ≠ s.buyer ∧ c.facts.source = (s.contract p.tender.contract).id ∧
  r.later = [resale g p a r c] ∧
  (available g p a r).before c.arose = false ∧
  r.through.before (saleTime g p a r c) = false ∧
  CessionRegistrationConsistency.model.admissible (regCase g p a r c)

theorem future_valid (valid : scope g p a r c) (t : Moment) (le : r.through.before t = false) :
    FutureAssignmentConsistency.model.admissible (futureCase g p a r c t) := by
  refine ⟨le,?_,valid.2.2.2.2.1,rfl,?_,rfl,rfl,rfl⟩
  · change r.through.before r.through = false
    simp [Moment.before]
  · simp [futureCase,Future.Description.covers,Option.any]

theorem exact_time (valid : scope g p a r c) (t : Moment) (le : r.through.before t = false) :
    ∃ o, Witness FutureAssignmentConsistency.model (futureCase g p a r c t) o ∧
      ∀ m, o = .identified (if c.facts.agreed.before (available g p a r)
        then .futureAcquisition else .existing) m ↔
        t.before (saleTime g p a r c) = false ∧ m = saleTime g p a r c := by
  obtain ⟨o,w⟩ := FutureAssignmentConsistency.future_realizable _ (future_valid g p a r c valid t le)
  refine ⟨o,w,?_⟩
  intro m
  have eq := w.1.2 m
  have kind : (futureCase g p a r c t).history.right.kind c.facts.agreed =
      (if c.facts.agreed.before (available g p a r) then .futureAcquisition else .existing) := by
    cases e : c.facts.agreed.before (available g p a r) <;>
      simp [Future.Right.kind,futureCase,e]
  rw [← kind]
  apply eq.trans
  change ((t.before (available g p a r) = false ∧ t.before c.facts.agreed = false ∧
    ∀ x, some c.notBefore = some x → t.before x = false) ∧ m = saleTime g p a r c) ↔ _
  have bound (u v : Moment) : t.before (Future.later u v) = false ↔
      t.before u = false ∧ t.before v = false := by
    unfold Future.later
    split <;> rename_i hh <;> simp [Moment.before] at hh ⊢ <;> omega
  simp [saleTime,bound]

end Obligations.Audit.BookCash
