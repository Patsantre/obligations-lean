import Audit.BookCashRecovery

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

structure Closing where
  debtorId : String
  debtorTime : Moment
  debtorPaid : Nat
  suretyId : String
  suretyTime : Moment
  sent : Nat

variable (f : Closing)

def middlePlan : Shift String P :=
  let payment : ClaimTransfer.Entry String (DebtAssumption.Posting String P Unit) :=
    ⟨contractId p,f.debtorId,f.debtorTime,.external ⟨u.incoming,c.buyer,(),f.debtorPaid,.principal⟩⟩
  {u with journal := u.journal ++ [payment]}

def finalPlan : Shift String P :=
  let payment : ClaimTransfer.Entry String (DebtAssumption.Posting String P Unit) :=
    ⟨contractId p,f.suretyId,f.suretyTime,.external
      ⟨k.provider,c.buyer,(),f.sent,.priorSurety k.id u.incoming⟩⟩
  {u with journal := (middlePlan p c u f).journal ++ [payment]}

variable (first second : Proposal P) (before after : Nat)

def repeatAssessment : Assessment SuretyConsistency.RepeatHistory Unit :=
  ⟨⟨f.sent,before,after⟩,u.cut,u.known,()⟩

/-- Последний перевод зачислен в пределах требования. Весь учитываемый здесь
платёж поручителя относится к последней строке, более раннего излишка нет. -/
def closingFacts :=
  f.debtorTime.before f.suretyTime = true ∧ f.suretyTime.before u.cut = true ∧
  after ≤ before ∧ second.state.excess = 0 ∧
  first.state.account.remaining = second.state.account.remaining + f.debtorPaid ∧
  let credit := dischargedByBond p (finalPlan p c u k f) y k
  second.state.account.remaining = y.state.account.remaining + credit ∧
  credit + y.state.excess = f.sent ∧ credit ≤ after ∧ (y.state.excess = 0 ∨ credit = after)

def repeatLaw :=
  let part := Surety.splitPayment f.sent before after
  Witness SuretyConsistency.repeatModel (repeatAssessment u f before after) part ∧
  part.creditedFromSurety = dischargedByBond p (finalPlan p c u k f) y k ∧
  part.excess = y.state.excess ∧ part.repeated ≤ y.state.excess ∧
  part.repeated + (f.sent - min f.sent before) = y.state.excess ∧
  first.state.account.remaining = y.state.account.remaining + f.debtorPaid + part.creditedFromSurety

theorem repeat_read (facts : closingFacts p c u y k f first second before after) :
    repeatLaw p c u y k f first before after := by
  obtain ⟨_,_,ordered,_,debtor,surety,cash,le,full⟩ := facts
  obtain ⟨v,w⟩ := SuretyConsistency.repeat_realizable (repeatAssessment u f before after) ordered
  have eq : Surety.splitPayment f.sent before after = v := w.2 () () (.allocation _) rfl
  subst v
  refine ⟨w,?_⟩
  simp only [Surety.splitPayment]
  omega

def threeReads :=
  solveBond g p a z days r ev qs ds c x e u m mode h k = some (first,.incoming,before) ∧
  solveBond g p a z days r ev qs ds c x e (middlePlan p c u f) m mode h k = some (second,.incoming,after) ∧
  solveBond g p a z days r ev qs ds c x e (finalPlan p c u k f) m mode h k = some (y,status,n)

theorem repeat_registered : Paragraphs.Specializes SuretyConsistency.repeatModel
    (Paragraphs.entry ⟨.security,10⟩).statement := .direct

end Obligations.Audit.BookCash
