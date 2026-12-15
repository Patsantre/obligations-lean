import Audit.BookCashOffset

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

def postOffset :=
  AssignedSetoff.assessOn (denominated g p a r) m.other m.basis m.notice
    mode r.evidence.awareness m.early

def continuationLaw :=
  let net := afterOffset out o
  Witness (DebtAssumptionConsistency.model String P) (debtCase p c u) v ∧
  sideLaw g p a r c net u b v ∧
  (∀ t, v.effective = some t → objections g p a r c net u b v t) ∧
  inheritedLaw g p a r c net u b h ∧
  creditedAfter net b + b.account.remaining = o.holderRemaining ∧
  soldBalance g p days + out.discharged + o.applied + creditedAfter net b +
    b.account.remaining = (a.debts p.tender.contract).principal ∧
  ∀ last, estateBalance g p a r c net u b h = .ok last →
    (∀ n, last.recoverable = some n → n ≤ last.afterPayments) ∧
    last.afterPayments ≤ b.account.remaining ∧
    soldBalance g p days + out.discharged + o.applied + creditedAfter net b +
      (b.account.remaining - last.afterPayments) + last.afterPayments =
        (a.debts p.tender.contract).principal

/-- Повтор одного события в двух представлениях уступки допустим.
У последующих операций должны быть собственные идентификаторы. -/
def closedDates :=
  datedEstate g p c x u h ∧
  let later := m.notice.id :: (u.journal.map ClaimTransfer.Entry.id ++
    (h.payments ++ h.other).map Paid.id)
  BookWires.once later = true ∧
    later.all (fun id => !(r.payments.map ClaimTransfer.Entry.id).contains id) = true

instance closedDatesDecidable : Decidable (closedDates g p r c x u m h) := by
  unfold closedDates
  dsimp only
  infer_instance

def withOffset :=
  verdict g p a z days r ev qs ds c x e choice breach effect risk out ∧
  distinctNotice g p r x u m ∧ offsetLaw g p a days r c out m mode o ∧
  orderly g p r c x (afterOffset out o) u ∧
  runShift g p a r c (afterOffset out o) u = .ok (b,v) ∧ v.mode = .replacement ∧
  closedDates g p r c x u m h ∧ continuationLaw g p a days r c out u o b v h

private theorem sumParts {a b c d e f g : Nat} (x : a + b + (c+d) = g) (y : e+f=b) :
    a+c+d+e+f=g := by omega

theorem withOffset_exact (ok : inputs g p a z days) :
    withOffset g p a z days r ev qs ds c x e out u choice breach effect risk m mode o b v h ↔
      resolve g p a z days r ev qs ds c x e choice breach effect risk out = some true ∧
      distinctNotice g p r x u m ∧ postOffset g p a r m mode = .ok (some o) ∧
      orderly g p r c x (afterOffset out o) u ∧
      runShift g p a r c (afterOffset out o) u = .ok (b,v) ∧ v.mode = .replacement ∧
      closedDates g p r c x u m h := by
  rw [resolve_exact g p a z days r ev qs ds c x e ok]
  constructor
  · rintro ⟨prior,fresh,law,valid,read,active,dates,_⟩
    exact ⟨prior,fresh,(offset_exact g p a days r c x e out u m mode o prior.2.2.2.2.1
      fresh).mp law,valid,read,active,dates⟩
  rintro ⟨prior,fresh,posted,valid,read,active,dates⟩
  let net := afterOffset out o
  have law := (offset_exact g p a days r c x e out u m mode o prior.2.2.2.2.1 fresh).mpr posted
  have opening := offset_balance g p a z days r ev qs ds c x e out choice breach effect risk m mode o prior law
  obtain ⟨w,kept⟩ := shift_read g p a r c x net u b v valid read
  change creditedAfter net b + b.account.remaining = o.holderRemaining at kept
  change soldBalance g p days + o.holderRemaining + (out.discharged + o.applied) =
    (a.debts p.tender.contract).principal at opening
  refine ⟨prior,fresh,law,valid,read,active,dates,w,side_read g p a r c net u b v read,
    fun t => objections_read g p a r c x net u b v valid read t active,
    estate_read g p a r c x net u b h valid dates.1,kept,?_,?_⟩
  · exact sumParts opening kept
  · intro last result
    obtain ⟨le,cap⟩ := StatutoryDebt.Case.balanceBound (estateFile g p a r c net u b h)
      h.cut h.known (fun _ n => n) last result
    change last.afterPayments ≤ b.account.remaining at le
    refine ⟨cap,le,?_⟩
    rw [Nat.add_assoc _ (b.account.remaining - _),Nat.sub_add_cancel le]
    exact sumParts opening kept

theorem readings (other : AssignedSetoff.Result P)
    (primary : offsetLaw g p a days r c out m .sarbash2016 o)
    (later : offsetLaw g p a days r c out m .plenum54 other) :
    o.retained = other.retained ∧ o.holderBefore = other.holderBefore ∧
    o.holderRemaining + o.ledger.applied m.notice.id =
      other.holderRemaining + other.ledger.applied m.notice.id ∧
    (o.holderRemaining = other.holderRemaining ↔
      o.ledger.applied m.notice.id = other.ledger.applied m.notice.id) := by
  obtain ⟨_,_,_,l,n,sum,_⟩ := primary
  obtain ⟨_,_,_,l',n',sum',_⟩ := later
  exact ⟨l.trans l'.symm,n.trans n'.symm,by omega,by omega⟩

end Obligations.Audit.BookCash
