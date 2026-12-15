import Audit.BookOrderFormCommonRequest
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace Common
open Timeline Timeline.Slices Timeline.Slices.Vouchers
variable (ar : Archive P) (r : Request P B) (early : Early) (x : Loaded P B)

theorem unique_hit {α : Type} (xs : List α) (test : α → Bool) (v : α)
    (h : Events.unique (xs.filter test) = some v) : test v = true := by
  have m : v ∈ xs.filter test := by
    cases e : xs.filter test with
    | nil => rw [e] at h; contradiction
    | cons u us =>
      rw [e] at h
      cases us with
      | nil => cases h; exact .head _
      | cons => contradiction
  exact (List.mem_filter.mp m).2

variable (form : Intake.Desk.Form P B)

theorem links (found : lookup ar r form) (ok : inputs rows form early x) :
    payment ar.journal (debtOf x.packet.p) x.packet.p.suretyPayment.day = some x.packet.p ∧
    courtAt ar (courtId x.packet.q) = some x.packet.q ∧
    Events.bankAt ar (bankId (Events.raw x.packet.bank)) = some (Events.raw x.packet.bank) := by
  obtain ⟨p,q,b,hp,hq,hb,rfl⟩ := found
  have debt := unique_hit ar.journal.payments
    (fun p => decide (debtOf p = r.debt ∧ p.suretyPayment.day = r.paid)) p hp
  have court := unique_hit ar.courts (fun q => decide (courtId q = r.court)) q hq
  have bank := unique_hit ar.banks (fun b => decide (bankId b = r.bank)) b hb
  obtain ⟨a,c⟩ := of_decide_eq_true debt
  have eq := ok.1.1
  have pe : x.packet.p = p := congrArg (fun y : Intake.Desk.Form P B => y.p) eq
  have qe : x.packet.q = q := congrArg (fun y : Intake.Desk.Form P B => y.q) eq
  have be : Events.raw x.packet.bank = b := congrArg (fun y : Intake.Desk.Form P B =>
    (⟨y.bank.ledger,y.bank.rates,y.bank.loss,y.bank.established⟩ : BankEntry P)) eq
  rw [pe,qe,be,a,c,of_decide_eq_true court,of_decide_eq_true bank]
  exact ⟨hp,hq,hb⟩

end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
