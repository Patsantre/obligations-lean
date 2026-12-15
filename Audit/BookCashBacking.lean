import Audit.BookCashBond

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

/-- Срез уже просроченного капитала. Дата свёртки не заменяет даты исходного журнала. -/
def securedLedger : Security.Installments String P :=
  let face := y.posting.holderRemaining
  let paid := creditedAfter (afterOffset y.totals y.posting) y.state
  ⟨contractId p,u.incoming,c.buyer,u.cut.day,face,[⟨u.cut.day,face⟩],by simp,
    [⟨u.cut.day,paid⟩]⟩

def backingCase (status : Support) : Assessment (SecurityConsistency.History String P Unit) Unit :=
  let i : Security.Instrument String :=
    ⟨contractId p,.surety,decide (status = .incoming),none,false,true⟩
  ⟨⟨securedLedger p c u y,.binding,{},fun _ => i⟩,u.cut,u.known,()⟩

def supportedAmount (status : Support) : Nat :=
  if status = .incoming then y.state.account.remaining else 0

def backingWitness (status : Support) :=
  ∃ result, Witness SecurityConsistency.model (backingCase p c u y status) result ∧
    result.1.principal.balance = y.state.account.remaining ∧
    result.1.principal.due = y.state.account.remaining ∧
    result.1.principal.debtor = u.incoming ∧ result.1.principal.creditor = c.buyer ∧
    result.1.backing () = (if supportedAmount y status = 0 then .absent
      else .accessory .contract (supportedAmount y status))

theorem backing_read (yes : solution g p a z days r ev qs ds c x e u choice m mode h y) (status : Support) :
    backingWitness p c u y status := by
  have clock : u.known.before u.cut = false := yes.2.2.2.1.2.2.1
  have sum : creditedAfter (afterOffset y.totals y.posting) y.state + y.state.account.remaining =
      y.posting.holderRemaining := yes.2.2.2.2.2.2.2.2.2.2.2.1
  let q := backingCase p c u y status
  obtain ⟨result,w⟩ := SecurityConsistency.security_realizable q clock
  have sub : y.posting.holderRemaining - creditedAfter (afterOffset y.totals y.posting) y.state =
      y.state.account.remaining := by omega
  have balance := w.1.2.2.2.2.1
  have due : result.1.principal.due = min result.1.principal.balance
      (Security.totalBy q.history.loan.schedule u.cut.day - Security.totalBy q.history.loan.payments u.cut.day) :=
    w.1.2.2.2.2.2.1.2
  simp [q,backingCase,securedLedger,Security.totalBy,sub] at balance
  simp [q,backingCase,securedLedger,Security.totalBy,balance,sub] at due
  refine ⟨result,w,balance,due,w.1.2.2.1,w.1.2.2.2.1,?_⟩
  have read : (q.history.instrument ()).backing
      (Security.loanPosition q.history.loan .binding {} u.cut.day) = result.1.backing () :=
    w.2 () () (.backing _) rfl
  rw [← read]
  by_cases hp : status = .incoming <;>
    simp [q,backingCase,securedLedger,Security.Instrument.backing,Security.Instrument.recognizes,
      Security.loanPosition,Security.Installments.position,Security.Installments.positionAfterReturns,
      Security.totalBy,hp,sub,supportedAmount]

theorem bond_registered :
    Paragraphs.Specializes (SecurityConsistency.model (K := String) (P := P) (J := Unit))
      (Paragraphs.entry ⟨.security,0⟩).statement ∧
    Paragraphs.Specializes (SuretyConsistency.model (K := String) (P := P))
      (Paragraphs.entry ⟨.security,5⟩).statement ∧
    Paragraphs.Specializes (SuretyConsistency.model (K := String) (P := P))
      (Paragraphs.entry ⟨.security,6⟩).statement ∧
    Paragraphs.Specializes (SuretyConsistency.model (K := String) (P := P))
      (Paragraphs.entry ⟨.security,7⟩).statement ∧
    Paragraphs.Specializes (SuretyConsistency.model (K := String) (P := P))
      (Paragraphs.entry ⟨.security,8⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg |
    apply Paragraphs.Specializes.arg | constructor

end Obligations.Audit.BookCash
