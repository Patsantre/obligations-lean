import Audit.BookCashContractJoint
import Audit.AssignedBar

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

structure Offset (P : Type) where
  other : Discharge.Book String P
  basis : AssignedSetoff.Basis P
  notice : Setoff.Notice P
  early : AssignedSetoff.EarlyScope := .unresolved

variable (m : Offset P) (mode : AssignedSetoff.Reading) (o : AssignedSetoff.Result P)

def denominated : Denominated P Unit :=
  let v := history g p a
  let ns := NoticeCalendar.current (FundedSeries.book v r) (NoticeCopies.letters r.copies) r.through
  ⟨FundedSeries.chain v r ns,contractId p,(s.contract p.tender.contract).dueDay,
    .money g.wires.ruble,contractId p⟩

def offsetCase : AssignedBar.Input P Unit :=
  ⟨⟨denominated g p a r,m.other,m.basis,m.notice,r.evidence.awareness⟩,
    r.through,r.through,(mode,m.early)⟩

def distinctNotice :=
  m.notice.delivered = some r.through ∧
  m.notice.id ∉ reserved g p x ∧ m.notice.id ∉ r.payments.map ClaimTransfer.Entry.id ∧
  m.notice.id ∉ u.journal.map ClaimTransfer.Entry.id

def offsetLaw :=
  Witness (AssignedBar.model P Unit) (offsetCase g p a r m mode) o ∧
  o.notice = m.notice ∧ o.holder = c.buyer ∧ o.retained = soldBalance g p days ∧
  o.holderBefore = out.due ∧ o.ledger.applied m.notice.id + o.holderRemaining = out.due ∧
  SetoffPostingConsistency.volume m.notice.id o.ledger.book.records =
    2 * o.ledger.applied m.notice.id ∧
  (m.notice.active.limitationExpired.atTime r.through = some true →
    o.ledger.entries = [] ∧ o.holderRemaining = out.due)

theorem offset_exact (books : sameBooks g p a days r c x e out)
    (fresh : distinctNotice g p r x u m) :
    offsetLaw g p a days r c out m mode o ↔ AssignedBar.produced (offsetCase g p a r m mode) o := by
  let f := offsetCase g p a r m mode
  have delivered : AssignedBar.delivered f := ⟨fresh.1,rfl⟩
  rw [offsetLaw,AssignedBar.witness _ _ delivered]
  refine ⟨And.left,fun run => ⟨run,?_⟩⟩
  obtain ⟨t,state,time,read,notice,_,_,_,holder,retained,share⟩ := AssignedSetoff.assessed_on
    (denominated g p a r) m.other m.basis m.notice mode r.evidence.awareness m.early o run
  have eq := Option.some.inj (time.symm.trans fresh.1)
  subst t
  obtain ⟨doc,v,last,_,_,final,fit⟩ := books
  have same := Except.ok.inj (read.symm.trans final)
  subst state
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,owner,left,_,_,kept⟩ := fit
  have cap := o.withinShare
  have total : o.ledger.applied m.notice.id + o.holderRemaining = out.due := by
    rw [← notice,← share.trans left]
    exact Nat.add_sub_of_le cap
  refine ⟨notice,holder.trans owner,retained.trans kept,share.trans left,total,
    AssignedBar.volume f o run,?_⟩
  intro expired
  have empty := AssignedBar.barred f o delivered run expired
  exact ⟨empty,by simpa [Setoff.Result.applied,empty] using total⟩

def afterOffset : Totals :=
  {out with due := o.holderRemaining,discharged := out.discharged + o.applied}

theorem offset_balance (prior : verdict g p a z days r ev qs ds c x e choice breach effect risk out)
    (law : offsetLaw g p a days r c out m mode o) :
    soldBalance g p days + (afterOffset out o).due + (afterOffset out o).discharged =
      (a.debts p.tender.contract).principal := by
  have sum := before_shift g p a z days r ev qs ds c x e out choice breach effect risk prior
  have paid := law.2.2.2.2.2.1
  simp only [afterOffset,AssignedSetoff.Result.applied,law.2.1]
  omega

end Obligations.Audit.BookCash
