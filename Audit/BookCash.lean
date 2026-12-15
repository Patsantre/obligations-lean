import Audit.BookRevaluationJoint
import Audit.ThirdPartyTitle

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {K P I B L Q R : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B] [DecidableEq P]

structure Cash (s : Sales K P I) (Q R : Type) where
  tender : Tender s
  handover : Handover tender
  payer : P
  debtor : payer ≠ s.buyer
  seller : payer ≠ s.seller
  offer : Offer313
  money : ∃ late, offer.performance = .money late
  basis : SarbashBasis
  request : Option Nat
  readyForProof : Bool
  instrument : K
  receiptId : K
  eventId : K
  standards : ProperPerformance.Standards Q R AmountOnDay
  facts : SeveralDebtors.ClaimFacts
  event : SeveralDebtors.PersonalEvent

variable (g : Dossier s B L) (p : Cash s Q R)

def stamp := (p.handover.visibleCredit g.horizon.cut.day).elim g.horizon.cut.day AmountOnDay.day

def payment : Row :=
  ⟨stamp g p,p.tender.contract,p.handover.credited g.horizon.cut.day⟩

theorem timing (offered : p.handover.cash.day ≤ g.horizon.cut.day) :
    p.handover.cash.day ≤ stamp g p ∧ stamp g p ≤ g.horizon.cut.day ∧
    p.handover.credited (stamp g p) = (payment g p).amount := by
  have early (e : AmountOnDay) (eq : p.handover.creditEvent = some e) :
      p.handover.cash.day ≤ e.day := by
    unfold Handover.creditEvent at eq
    split at eq
    · cases eq; exact Nat.le_refl _
    · cases v : p.handover.reachedSeller with
      | none => rw [v] at eq; contradiction
      | some z => rw [v] at eq; cases eq; exact z.afterHandover
  cases e : p.handover.creditEvent with
  | none => simp [stamp,payment,Handover.credited,Handover.visibleCredit,e,Option.elim,offered]
  | some z =>
    by_cases vis : z.day ≤ g.horizon.cut.day
    · simp [stamp,payment,Handover.credited,Handover.visibleCredit,e,Option.elim,vis,early z e]
    · simp [stamp,payment,Handover.credited,Handover.visibleCredit,e,Option.elim,vis,offered]

def target (a : BookRevaluation.Position) : Tender (frame s a) :=
  ⟨p.tender.contract,p.tender.recipient,p.tender.proof⟩

def history (a : BookRevaluation.Position) : ThirdPartyClaims.History (target p a) Q R :=
  let cash : Handover (target p a) :=
    ⟨p.handover.cash,p.handover.authority,p.handover.reachedSeller⟩
  let pay : ThirdPayment (target p a) :=
    ⟨⟨snapshot g.wires a,cash⟩,p.payer,p.debtor,p.seller,p.offer,p.money,p.basis.internal⟩
  ⟨⟨⟨pay,p.basis⟩,stamp g p,p.request,p.readyForProof,p.instrument,p.receiptId,p.eventId⟩,
    p.standards,p.facts,p.event⟩

def assessment (a : BookRevaluation.Position) :=
  ThirdPartyCalendar.atDay (history g p a) ⟨stamp g p,0⟩

theorem admissible (a : BookRevaluation.Position) (offered : p.handover.cash.day ≤ g.horizon.cut.day) :
    ThirdPartyClaims.valid (assessment g p a) :=
  ⟨⟨by change (Moment.mk _ 0).before ⟨_,0⟩ = false; simp [Moment.before],rfl,rfl⟩,
    (timing g p offered).1⟩

end Obligations.Audit.BookCash
