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
def residual : BookExit.Account P :=
  ⟨⟨s.second.id,file.work,file.buyer,file.seller⟩,hearing.day+5,due,rest,positive,smaller⟩

variable (part objected intact : Bool) (vote : ClaimTransfer.Statutory.Evidence)
variable (settled forgiven : Nat) (kept : Bool)

def exitLaw :=
  let account := residual (s := s) file hearing due rest positive smaller
  collectionLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra ∧
  BookExit.accordLaw account (BookExit.reading profile) part settled ∧
  BookExit.releaseLaw account objected intact forgiven ∧
  BookExit.novationLaw account flow.guarantor vote kept ∧
  account.key.debtor = actor.claim.debtor ∧ account.key.creditor = actor.claim.creditor ∧
  account.key.duty = actor.claim.duty ∧
  account.due + flow.paid = BookWork.lossBy file quote spot method ∧
  (forgiven = settled ↔ part = true ∧ objected = false ∧ intact = true)

theorem exit_exact :
    exitLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept ↔
    let account := residual (s := s) file hearing due rest positive smaller
    collectionLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra ∧
    BookExit.check account (BookExit.reading profile) part ∧
    BookExit.releaseCheck account objected intact ∧
    (∃ r, BookExit.changed account flow.guarantor vote r) ∧
    (BookExit.deed account flow.guarantor vote).continues (BookExit.instrument account flow.guarantor)
      (BookExit.t account 6) = .ok kept ∧
    settled = BookExit.after account part ∧
    forgiven = (BookExit.finalRelease account objected intact).2.2 := by
  dsimp only [exitLaw]
  rw [BookExit.accord_exact,BookExit.release_exact,BookExit.novation_exact]
  constructor
  · rintro ⟨prior,⟨ac,x1⟩,⟨rel,x2⟩,⟨_,nov,read⟩,_⟩
    exact ⟨prior,ac,rel,nov,read,x1,x2⟩
  · rintro ⟨prior,ac,rel,nov,read,rfl,rfl⟩
    have same := prior.1.2.1
    have sum := ((collection_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra).mp prior).2.2.1
    refine ⟨prior,⟨ac,rfl⟩,⟨rel,rfl⟩,⟨flow.distinct.2,nov,read⟩,?_,?_,?_,?_,?_⟩
    · rw [same]; rfl
    · rw [same]; rfl
    · rw [same]; rfl
    · change due + flow.paid = _
      rw [sum,Nat.sub_add_cancel flow.within]
    · cases part <;> cases objected <;> cases intact <;>
        simp [BookExit.finalRelease,BookExit.after,residual] <;> omega

theorem exit_unique (b c' : Nat) (k' : Bool)
    (hx : exitLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept)
    (hy : exitLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote b c' k') :
    settled = b ∧ forgiven = c' ∧ kept = k' := by
  obtain ⟨_,_,_,_,read,x1,x2⟩ := (exit_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept).mp hx
  obtain ⟨_,_,_,_,read',y1,y2⟩ := (exit_exact g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote b c' k').mp hy
  exact ⟨x1.trans y1.symm,x2.trans y2.symm,Except.ok.inj (read.symm.trans read')⟩

def titleExit :=
    let account := (residual (s := s) file hearing due rest positive smaller)
    exitLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept ∧
    file.seller ≠ file.buyer ∧ flow.senior ≠ flow.guarantor ∧
    BookExit.titleLaw account flow.guarantor flow.senior 1 file.seller ∧
    BookExit.titleLaw account flow.guarantor flow.senior 2 flow.guarantor ∧
    BookExit.titleLaw account flow.guarantor flow.senior 4 flow.senior

theorem title_exact : titleExit g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept ↔
    let account := (residual (s := s) file hearing due rest positive smaller)
    exitLaw g p a z days r ev qs ds c x e u m mode h k j early f bank rates t v plan outcome group pool order entry clause profile file hearing record day offer issuer route incident penalty actor blocked quote refusal cost spot method flow called due extra rest positive smaller part objected intact vote settled forgiven kept ∧
    file.seller ≠ file.buyer ∧ flow.senior ≠ flow.guarantor ∧
    BookExit.holding account flow.guarantor flow.senior 1 file.seller ∧
    BookExit.holding account flow.guarantor flow.senior 2 flow.guarantor ∧
    BookExit.holding account flow.guarantor flow.senior 4 flow.senior := by
  dsimp only [titleExit]
  constructor
  · rintro ⟨prior,distinct,other,first,second,third⟩
    exact ⟨prior,distinct,other,
      (BookExit.title_exact (residual (s := s) file hearing due rest positive smaller) flow.guarantor flow.senior 1 file.seller (by decide) distinct).mp first,
      (BookExit.title_exact (residual (s := s) file hearing due rest positive smaller) flow.guarantor flow.senior 2 flow.guarantor (by decide) flow.distinct.2).mp second,
      (BookExit.title_exact (residual (s := s) file hearing due rest positive smaller) flow.guarantor flow.senior 4 flow.senior (by decide) flow.other.2).mp third⟩
  · rintro ⟨prior,distinct,other,first,second,third⟩
    exact ⟨prior,distinct,other,
      (BookExit.title_exact (residual (s := s) file hearing due rest positive smaller) flow.guarantor flow.senior 1 file.seller (by decide) distinct).mpr first,
      (BookExit.title_exact (residual (s := s) file hearing due rest positive smaller) flow.guarantor flow.senior 2 flow.guarantor (by decide) flow.distinct.2).mpr second,
      (BookExit.title_exact (residual (s := s) file hearing due rest positive smaller) flow.guarantor flow.senior 4 flow.senior (by decide) flow.other.2).mpr third⟩

theorem exit_registered (P : Type) [DecidableEq P] :
    Paragraphs.Specializes (BondConfusionConsistency.model P) (Paragraphs.entry ⟨.termination,6⟩).statement ∧
    Paragraphs.Specializes AccordDischargeConsistency.model (Paragraphs.entry ⟨.termination,0⟩).statement ∧
    Paragraphs.Specializes AccordDischargeConsistency.model (Paragraphs.entry ⟨.termination,2⟩).statement ∧
    Paragraphs.Specializes (NovationConsentConsistency.model P) (Paragraphs.entry ⟨.termination,7⟩).statement ∧
    Paragraphs.Specializes ForgivenessConsentConsistency.model (Paragraphs.entry ⟨.termination,8⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg |
    apply Paragraphs.Specializes.arg | constructor

end Obligations.Audit.BookCash
