import Audit.BookCashEarly
import Audit.FundedSearch

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {K P I B L Q R : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D K P)

/-- После среза продолжаем тот же рублёвый долг. Ранее зарегистрированные
переводы не используются повторно в проводках по перешедшему требованию. -/
def follows :=
  g.horizon.cut.before r.through = true ∧
  0 < (payment g p).amount ∧
  ((days g.horizon.cut.day).debts p.tender.contract).principal =
    (z.debts p.tender.contract).principal ∧
  (g.wires.rows.all fun x =>
    match legalDay x.wire (reading g.profile) with
    | some (some d) => decide (d ≤ stamp g p ∨ r.through.day < d)
    | _ => true) = true ∧
  (r.payments.all fun x => g.horizon.cut.before x.time &&
    !(g.wires.rows.map Entry.id).contains x.id && x.id != p.receiptId) = true

theorem frozen (follow : follows g p z days r)
    (offered : p.handover.cash.day ≤ g.horizon.cut.day) :
    p.handover.credited (stamp g p) = p.handover.credited r.through.day := by
  rw [(timing g p offered).2.2]
  have pos := follow.2.1
  have t := follow.1
  simp [Moment.before] at t
  have le : g.horizon.cut.day ≤ r.through.day := by omega
  unfold payment at pos ⊢
  cases e : p.handover.creditEvent with
  | none => simp [Handover.credited,Handover.visibleCredit,e] at pos
  | some x =>
    by_cases ok : x.day ≤ g.horizon.cut.day
    · simp [Handover.credited,Handover.visibleCredit,e,ok,Nat.le_trans ok le]
    · simp [Handover.credited,Handover.visibleCredit,e,ok] at pos

def matchesShares (x y : ThirdPartyClaims.Outcome P I) :=
  x.money.received.credited = y.money.received.credited ∧
  x.money.third.sellerPrincipal = y.money.third.sellerPrincipal ∧
  x.money.third.acquiredPrincipal = y.money.third.acquiredPrincipal

theorem stable (follow : follows g p z days r)
    (offered : p.handover.cash.day ≤ g.horizon.cut.day)
    (x y : ThirdPartyClaims.Outcome P I)
    (w : Witness ThirdPartyClaims.model (assessment g p a) x)
    (laterView : Snapshot (history g p a) r.through y) :
    matchesShares x y := by
  let h := history g p a
  let d : Moment := ⟨stamp g p,0⟩
  have cr : h.payment.file.handover.credited d.day =
      h.payment.file.handover.credited r.through.day := frozen g p z days r follow offered
  have same : taken h d = taken h r.through := by unfold taken; rw [cr]
  obtain ⟨cx,sx,ax⟩ := amounts h d x w
  obtain ⟨cy,sy,ay⟩ := amounts h r.through y laterView
  rw [same] at sx
  refine ⟨cx.trans (cr.trans cy.symm),Nat.add_right_cancel (sx.trans sy.symm),?_⟩
  rw [ax,ay]
  unfold right
  rw [same]

end Obligations.Audit.BookCash
