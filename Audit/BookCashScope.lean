import Audit.BookExitThing
import Audit.BookExitPersonal
import Audit.BookExitFiling
import Audit.BookExitRisk
import Audit.BookCashExit
import Audit.BookExitTitle
import Audit.BookCashCollection
import Audit.BookExitRelease
import Audit.BookExitNew
import Audit.BookWorkRecovery
import Audit.BookWorkRemedies
import Audit.BookWorkActor
import Audit.BookElectionCourt
import Audit.BookOmission
import Audit.BookClaimants
import Audit.BookCoDebtors
import Audit.BookBankRegistered

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {P I B L Q R : Type} {s : Sales String P I} [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D String P)
variable (ev : List (Attribution String P)) (qs : List (Observation P)) (ds : List Demand)
open ClaimTransfer
open ClaimTransfer.Formality
variable (c : Sale String P)
open ClaimTransfer.Priority
variable (x : Contest String P)
variable (e : Receipt String P)
open DebtAssumption
open AssignedSetoff (Reading)
variable (out : Totals) (u : Shift String P)
variable (choice : Option Nat) (breach : Bool) (effect : Effect) (risk : Risk String P)
variable (m : Offset P) (mode : AssignedSetoff.Reading) (o : AssignedSetoff.Result P)
variable (b : Running String P o.holderRemaining) (v : Decision) (h : Estate String P)

variable (y : Proposal P)

variable (k : Bond P)

variable (j : Attempt String P) (early : Refusal)
variable (status : Support) (n : Nat)
variable (last : StatutoryDebt.Balance P Nat)

variable (f : Closing) (first second : Proposal P) (before after : Nat)

open IndependentGuarantee.GuarantorLiability (Award Interest)
variable (bank : BookBank.Contract P) (rates : Interest) (t : ClosingResult P) (v : Award String P)

open BookCoDebtors
variable (plan : BookDeposit.Plan) (outcome : BookDeposit.Totals)
variable {count : Nat} (group : Extension (priceLedger g days plan) outcome count)


variable {num : Nat} {venue : Deposit.Venue}
variable (pool : BookLodging.Pool group num) (order : BookLodging.Instruction venue)
variable (entry : BookLodging.Cash venue g.horizon.cut.day)


variable (clause : BookOmission.Clause) (profile : BookReadings.Profile)


variable (file : BookElection.File P)
variable (hearing : BookElection.Hearing file)
variable (record : PerformanceInKind.CourtRecord (BookElection.hearing file hearing))
variable (day : Nat) (offer : BookElection.Offer file)


variable (issuer : PublicAct.Issuer P) (route : ClaimTransfer.Statutory.Evidence)
variable (incident : BookWork.Incident file)


variable (penalty : Nat) (actor : PerformanceActors.Attribution String P)
variable (blocked : Bool) (quote : BookWork.Quote file)


variable (refusal : Bool) (cost spot : Nat) (method : BookWork.Remedy)
variable (flow : BookWork.Flow file (BookWork.lossBy file quote spot method))
variable (called due extra : Nat)


variable (rest : Nat) (positive : 0 < rest) (smaller : rest < due)

variable (part objected intact : Bool) (vote : ClaimTransfer.Statutory.Evidence)
variable (settled forgiven : Nat) (kept : Bool)
open PersonalLiquidationConsistency (Sequence)

def coveredScenarios (seq : Sequence) (certain : Bool) (amount : Nat) :=
  let balance := residual (s := s) file hearing due rest positive smaller
  titleExit g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept ∧
  BookExit.raceLaw balance flow.senior ∧ BookExit.riskLaw balance ∧
  BookExit.supportLaw balance seq ∧
  Composition.Witness SuretyConsistency.filingModel (BookExit.filing balance certain) amount

variable (seq : Sequence) (certain : Bool) (amount : Nat)

theorem coveredScenarios_exact : coveredScenarios g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain amount ↔
    let balance := residual (s := s) file hearing due rest positive smaller
    titleExit g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept ∧
    (BookExit.race balance flow.senior).supported (BookExit.t balance 8) (BookExit.t balance 9) ∧
    BookExit.riskLaw balance ∧ BookExit.supportLaw balance seq ∧
    rest ≤ amount ∧ amount ≤ (if certain then rest else due) := by
  dsimp only [coveredScenarios]
  rw [BookExit.race_exact,BookExit.filing_exact]
  rfl

theorem possible_amounts
    (existsOne : ∃ n, coveredScenarios g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain n) :
    coveredScenarios g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain amount ↔
      rest ≤ amount ∧ amount ≤ (if certain then rest else due) := by
  obtain ⟨_,w⟩ := existsOne
  obtain ⟨title,race,risk,support,_⟩ := (coveredScenarios_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain _).mp w
  rw [coveredScenarios_exact]
  exact ⟨fun h => h.2.2.2.2,fun b => ⟨title,race,risk,support,b⟩⟩

theorem agree_exact (b1 b2 : Nat) (flag : Bool)
    (given : coveredScenarios g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain amount) (other : Nat) :
    coveredScenarios g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote b1 b2 flag seq certain other ↔
      b1 = settled ∧ b2 = forgiven ∧ flag = kept ∧ rest ≤ other ∧
        other ≤ (if certain then rest else due) := by
  constructor
  · intro test
    obtain ⟨u1,u2,u3⟩ := exit_unique g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote b1 b2 flag settled forgiven kept test.1.1 given.1.1
    exact ⟨u1,u2,u3,((coveredScenarios_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote b1 b2 flag seq certain other).mp test).2.2.2.2⟩
  · rintro ⟨rfl,rfl,rfl,bounds⟩
    exact (possible_amounts g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote b1 b2 flag seq certain other ⟨_,given⟩).mpr bounds

theorem coveredScenarios_registered (P : Type) [DecidableEq P] :
    Paragraphs.Specializes (MaintenanceConsistency.maintenance (P := P) (B := Unit) (L := Unit))
      (Paragraphs.entry ⟨.performance,12⟩).statement ∧
    Paragraphs.Specializes SuretyConsistency.filingModel (Paragraphs.entry ⟨.security,11⟩).statement ∧
    Paragraphs.Specializes (IndividualThingConsistency.model String P (SaleAct String))
      (Paragraphs.entry ⟨.liability,6⟩).statement ∧
    Paragraphs.Specializes (IndemnityAutonomyConsistency.model String P)
      (Paragraphs.entry ⟨.liability,15⟩).statement ∧
    Paragraphs.Specializes PersonalLiquidationConsistency.model (Paragraphs.entry ⟨.termination,11⟩).statement ∧
    Paragraphs.Specializes PersonalLiquidationConsistency.model (Paragraphs.entry ⟨.termination,12⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg |
    apply Paragraphs.Specializes.arg | constructor

end Obligations.Audit.BookCash
