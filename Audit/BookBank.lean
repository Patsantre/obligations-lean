import Audit.IndependentGuaranteeConsistency
import Audit.GuaranteeReleaseConsistency
import Audit.GuaranteePacketConsistency
import Audit.GuaranteeCoverConsistency
import Audit.GuaranteeTerminationConsistency
import Audit.ParagraphReview
namespace Obligations.Audit.BookBank
open Consistency Composition IndependentGuarantee
open Surety (Moment)
variable {P : Type} [DecidableEq P]

structure Contract (P : Type) where
  id : String
  request : String
  bank : P
  ceiling : Nat
  linked : Bool
  requested : Nat
  paid : Nat
  consent : Nat := 0
  rules : Cover.Rules := {}

structure Ledger (P : Type) where
  principal : P
  beneficiary : P
  debt : String
  day : Nat
  balance : Nat
  contract : Contract P

variable (l : Ledger P)

def issue : Moment := ⟨l.day+1,1⟩
def sent : Moment := ⟨l.day+2,1⟩
def arrived : Moment := ⟨l.day+3,1⟩
def paidAt : Moment := ⟨l.day+4,1⟩
def cut : Moment := ⟨l.day+4,2⟩
def deadline := l.day+10

def formula : Quantity String :=
  if l.contract.linked then .atMost l.contract.ceiling (.observed l.debt) else .fixed l.contract.ceiling

def limit := if l.contract.linked then min l.contract.ceiling l.balance else l.contract.ceiling

def terms : Terms String P :=
  {id := l.contract.id,kind := .bankGuarantee,issued := (issue l).day,principal := l.principal,
   beneficiary := l.beneficiary,guarantor := l.contract.bank,secured := l.debt,subject := .money "RUB",
   quantity := formula l,validity := ⟨.dispatch,.dated (deadline l)⟩,callEvent := "неплатёж",
   originalBeneficiary := some l.beneficiary}

def document : Document String P :=
  {id := l.contract.id,issuerKind := .bank,writing := ⟨.paper,true,some l.contract.bank⟩,
   issueDate := some (issue l).day,principal := some l.principal,beneficiary := some l.beneficiary,
   guarantor := some l.contract.bank,secured := some l.debt,subject := .money "RUB",
   quantity := some (formula l),validity := some (terms l).validity,callEvent := some (terms l).callEvent}

def dispatch : Commencement.History String P :=
  {entries := [⟨l.contract.id,l.contract.bank,l.beneficiary,issue l,.dispatched,true⟩],
   completeThrough := some (.endOfDay (cut l).day)}

def raw : Presentation.Filing String P :=
  {main := {guarantee := l.contract.id,demand := l.contract.request,fromParty := l.beneficiary,
            toParty := l.contract.bank,channel := .post,sent := sent l,delivery := .received (arrived l)},
   form := .signedPaper,subject := (terms l).subject,requested := l.contract.requested,
   ground := (terms l).callEvent,bodyStates := [(terms l).callEvent]}

def ask := (raw l).demandAt (sent l)

def receipt : IndependentGuarantee.Receipt String P :=
  ⟨l.contract.id,l.contract.request,l.contract.bank,l.beneficiary,(terms l).subject,(paidAt l).day,l.contract.paid⟩

def book (posted : Bool) : Case String P :=
  {sentOn := none,issueHistory := some (dispatch l),filings := some [raw l],
   observed := fun key day => if key == l.debt && l.day ≤ day then some l.balance else none,
   demandOrder := fun _ => some (sent l).withinDay,paymentOrder := fun _ => some (paidAt l).withinDay,
   receipts := if posted then [receipt l] else []}

def file (posted : Bool) : Variation.File String P :=
  {original := document l,caseData := book l posted}

def releaseCase : Assessment (GuaranteeReleaseConsistency.File String P) Unit :=
  ⟨⟨dispatch l,l.contract.id,⟨l.contract.bank,l.beneficiary,l.principal⟩⟩,cut l,cut l,()⟩

def packetCase : Assessment (GuaranteePacketConsistency.PacketCase String P) Unit :=
  ⟨⟨file l true,l.contract.request,raw l,terms l,⟨sent l,.atTime (arrived l)⟩,sent l,arrived l,
    ⟨(issue l).day,deadline l,by simp [issue,deadline]; omega⟩⟩,cut l,cut l,()⟩

def demandCase (posted : Bool) : Assessment (IndependentGuaranteeConsistency.History String P) Unit :=
  ⟨⟨terms l,book l posted,ask l⟩,cut l,cut l,()⟩

def exposure (posted : Bool) :=
  (terms l).exposure (book l posted) (ask l) (cut l).day

def charged := min (limit l) l.contract.requested
def credit := min l.contract.paid (charged l)
def residual := charged l - credit l

def coverCase : Assessment GuaranteeCoverConsistency.Payment Unit :=
  ⟨⟨l.contract.paid,charged l,l.contract.consent,l.contract.rules⟩,cut l,cut l,()⟩

def parts := l.contract.rules.performance l.contract.paid (charged l) l.contract.consent
def reimburse := (parts l).proper + (parts l).byAgreement + (parts l).byConsent
def borne := l.contract.paid - reimburse l

theorem limit_read (posted : Bool) :
    (terms l).quantity.eval (book l posted).observed (cut l).day = some (limit l) := by
  cases h : l.contract.linked <;> simp [terms,formula,Quantity.eval,book,cut,h,limit]
  exact ⟨_,⟨by omega,rfl⟩,rfl⟩

end Obligations.Audit.BookBank
