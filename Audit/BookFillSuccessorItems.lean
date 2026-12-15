import Audit.BookFillSuccession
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

def fundedValue : SuccessorValue Id Party .payment :=
  let n := min p.suretyPayment.amount b
  .ok (n,principal p - n)

def assignedValue : ClaimTransferConsistency.Result Party :=
  let n := min m.quantity d.remaining.surety
  ⟨m.buyer,n,d.remaining.surety-n,0,0⟩

def notifiedValue : ClaimTransfer.Advice Id Party :=
  let missing := if m.proved then [] else [m.deal]
  ⟨m.buyer,some m.deal,missing,if !missing.isEmpty && m.elapsed then some p.opening.terms.surety else none⟩

def defenceValue :=
  let h := (objection m cut).history
  let dates := ClaimTransfer.Defences.NoticeDates.mk (ClaimTransfer.Defences.firstNotice h.certain)
    (ClaimTransfer.Defences.firstNotice h.candidates)
  dates.admits h.arisen

def ledgerIV : LedgerIV Id Party
  | .payment => fundedValue p b
  | .assignment => assignedValue d m
  | .advice => notifiedValue p m
  | .defence => defenceValue m cut

deriving instance DecidableEq for SuccessorKey

def lineIV (V : X → Type) (k : SuccessorKey) (v : SuccessorValue Id Party k)
    (credit : Option (Option Nat)) (sale : Option (Option Surety.Distribution)) :
    saleReport Id Party (successorValue Id Party V)
  | .inl .credit => credit
  | .inr (some (.inr (some (some (some none))))) => sale
  | .inr (some (.inr (some (some (some (some (.inl j))))))) => by
    exact if h : k = j then some (h ▸ v) else none
  | _ => none

def financeItem (V : X → Type) : Item Id Party (ivFields Id Party V) financeRoot :=
  ⟨whenPaid p,whenPaid p,⟨Id,Party,Unit,inferInstance,inferInstance,inferInstance,PUnit.unit⟩,
    fun _ => (financed p b m).history,fun v =>
      lineIV V .payment v (some (v.toOption.map Prod.fst)) none⟩

def existing := (first p).unreimbursed p.suretyPayment.day

def newCredit (total : Nat) :=
  if existing p ≤ total then some (total - existing p) else none

def resaleItem (V : X → Type) : Item Id Party (ivFields Id Party V) resaleRoot :=
  ⟨m.effective,m.effective,⟨Id,Party,Unit,inferInstance,inferInstance,inferInstance,PUnit.unit⟩,
    fun _ => (assigned p d m).history,fun v =>
      lineIV V .assignment v (some (newCredit p (v.holderLeft + v.retainedLeft + d.toSurety))) (some (some d))⟩

def letterItem (V : X → Type) : Item Id Party (ivFields Id Party V) letterRoot :=
  ⟨m.delivered,m.delivered,⟨Id,Party,PUnit.unit⟩,
    fun _ => (letter p m).history,fun v => lineIV V .advice v none none⟩

def defenceItem (V : X → Type) : Item Id Party (ivFields Id Party V) defenceRoot :=
  ⟨cut,cut,PUnit.unit,fun _ => (objection m cut).history,fun v => lineIV V .defence v none none⟩

end Obligations.Audit.BookFill
