import Audit.BookCashScope
import Audit.BookFineJoint
import Audit.BookBankGapLedger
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


variable (seq : Sequence) (certain : Bool) (amount : Nat)


theorem change_choice (ok : inputs g p a z days)
    (initial : securedSolution g p a z days r ev qs ds c x e u (pick g days) m mode h y k j early status n)
    (newChoice : BookFine.possible (docket g days) choice) :
    securedSolution g p a z days r ev qs ds c x e u choice m mode h y k j early status n := by
  have cond : conditions g days := ok.2.2.2.2.2.2.2.2
  have allow := (BookFine.range_exact _ cond.2.2.2.1 _).mp newChoice
  have same := solution_range g p a z days r ev qs ds c x e u (pick g days) m mode h y ok initial.1.1 choice
  exact ⟨⟨same.mpr allow,initial.1.2⟩,initial.2⟩

def sameAward :=
  securedSolution g p a z days r ev qs ds c x e u choice m mode h t.1.1 k j early t.1.2.1 t.1.2.2 ∧
  securedSolution g p a z days r ev qs ds c x e (middlePlan p c u f) choice m mode h t.2.1.1 k j early t.2.1.2.1 t.2.1.2.2 ∧
  securedSolution g p a z days r ev qs ds c x e (finalPlan p c u k f) choice m mode h t.2.2.1.1 k j early t.2.2.1.2.1 t.2.2.1.2.2

theorem stages (ok : inputs g p a z days)
    (prior : coveredScenarios g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept seq certain amount) :
    sameAward g p a z days r ev qs ds c x e u choice m mode h k j early f t ↔ BookFine.possible (docket g days) choice := by
  have cond : conditions g days := ok.2.2.2.2.2.2.2.2
  have base := prior.1.1.1.1.1.1.1.1.1.1.1.1
  obtain ⟨one,two,_,_,firstRead,nextRead,lastRead,_⟩ := base
  constructor
  · intro test
    have same := solution_range g p a z days r ev qs ds c x e u (pick g days) m mode h t.1.1 ok firstRead.1.1 choice
    exact (BookFine.range_exact _ cond.2.2.2.1 _).mpr (same.mp test.1.1.1)
  · intro selected
    unfold sameAward
    rw [one,two]
    exact ⟨change_choice g p a z days r ev qs ds c x e _ choice m mode h _ k j early _ _ ok firstRead selected,
      change_choice g p a z days r ev qs ds c x e _ choice m mode h _ k j early _ _ ok nextRead selected,
      change_choice g p a z days r ev qs ds c x e _ choice m mode h _ k j early _ _ ok lastRead selected⟩

end Obligations.Audit.BookCash
