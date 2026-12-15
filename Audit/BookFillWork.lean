import Audit.BookFillPluralJoint
import Audit.BookWorkRecovery
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookElection (Act)
variable {P : Type} [DecidableEq P]

structure WorkCase (P : Type) [DecidableEq P] where
  file : BookElection.File P
  contract : String
  hearing : BookElection.Hearing file
  record : PerformanceInKind.CourtRecord (BookElection.hearing file hearing)
  day : Nat
  incident : BookWork.Incident file
  quote : BookWork.Quote file
  spot : Nat
  method : BookWork.Remedy
  flow : BookWork.Flow file (BookWork.lossBy file quote spot method)
  called : Nat
  blocked : Bool
  issuer : PublicAct.Issuer P
  route : ClaimTransfer.Statutory.Evidence

inductive WorkKey where | choice | substitute | court | priority | cover | retained | expense | extra | delay | route
  deriving DecidableEq

def workRoot : WorkKey → Paragraph
  | .choice => ⟨.notion,3⟩
  | .substitute => ⟨.notion,4⟩
  | .court => ⟨.notion,5⟩
  | .priority => ⟨.performance,1⟩
  | .cover => ⟨.liability,1⟩
  | .retained => ⟨.liability,4⟩
  | .expense => ⟨.liability,5⟩
  | .extra => ⟨.liability,7⟩
  | .delay => ⟨.liability,13⟩
  | .route => ⟨.termination,9⟩

def workBlock (P : Type) [DecidableEq P] : Block WorkKey where
  root := workRoot
  distinct := by intro i j h; cases i <;> cases j <;> first | rfl | cases h
  need := by intro i; apply (bankRemaining_exact _).mp; cases i <;> rfl
  primary := by intro i; have h := leader_root (workRoot i); cases i <;> exact h
  unrestricted := by intro i; cases i <;> rfl
  args
    | .choice => ⟨Content Act,PUnit.unit⟩
    | .substitute => ⟨Act,PUnit.unit⟩
    | .court => ⟨P,Act,PUnit.unit⟩
    | .priority => PUnit.unit
    | .cover => ⟨String,P,inferInstance,inferInstance,PUnit.unit⟩
    | .retained => ⟨String,P,inferInstance,inferInstance,Act,PUnit.unit⟩
    | .expense => ⟨String,P,inferInstance,inferInstance,PUnit.unit⟩
    | .extra => ⟨String,P,inferInstance,inferInstance,Nat,PUnit.unit⟩
    | .delay => PUnit.unit
    | .route => ⟨P,inferInstance,PUnit.unit⟩

variable (job : WorkCase P) (t : BookReadings.Terms) (r : Profile)
local notation "F" => job.file
local notation "C" => job.contract
local notation "H" => job.hearing
local notation "I" => job.incident
local notation "Q" => job.quote
local notation "J" => workBlock P


def workDate : WorkKey → Moment
  | .choice | .substitute => ⟨job.file.requested,0⟩
  | .court => ⟨job.day,0⟩
  | .priority | .extra => BookWork.stamp F H 5
  | .delay => ⟨3,0⟩
  | .route => BookWork.moment F 2
  | _ => BookWork.beforeHearing F H

def workSource : (J).Source where
  cut := workDate job
  known := workDate job
  facts
    | .choice => (BookElection.statement F .deadlineMissed .creditorDemands (BookElection.pair F).substitute).history
    | .substitute => (BookElection.idle F).history
    | .court => (BookElection.assessment F H job.record job.day).history
    | .priority => (BookWork.allocation F H job.flow).history
    | .cover => (BookWork.coverAt F C H I Q job.spot (job.method == .deal)).history
    | .retained => (BookWork.caseAt F C H I).history
    | .expense => BookWork.order F C H I Q
    | .extra => (BookWork.request F H job.flow job.called).history
    | .delay => job.blocked
    | .route => (BookWork.routeAt F C job.issuer job.route).history

structure WorkOK : Prop where
  hearingDay : job.hearing.day ≤ job.day
  delay : BookWork.delayFacts F C H job.blocked
  same : (BookWork.result F C I).claim = BookWork.ref F C
  liable : BookWork.liability F C I = .liable
  possible : BookWork.ready F C job.issuer job.route
  paid : BookWork.supported F H job.flow job.called

end Obligations.Audit.BookFill
