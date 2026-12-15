import Audit.BookOrderFormCommonUnionCombine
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
namespace Union
variable (ar : Archive P) (early : Early) (x : Loaded P B)

open scoped Classical
attribute [local instance] bankEq sheetEq

theorem sufficient (base : Archive P) (inc : Includes base ar)
    (h : Backs x.packet (timing x.packet early) x.summary base) (ok : Safe ar early x) :
    Backs x.packet (timing x.packet early) x.summary (collapse ar) := by
  constructor
  · obtain ⟨m,a,_⟩ := selected _ _ _ h.paymentIn
    exact single_filter _ _ _ (inc.payments _ m) a
      (fun v j e => ok.payments v j (of_decide_eq_true e))
  · obtain ⟨m,a,_⟩ := winner _ _ _ _ _ h.saleIn
    exact make_winner _ _ _ _ _ (inc.sales _ m) a ok.sales
  · obtain ⟨m,a,_⟩ := selected _ _ _ h.bankIn
    exact single_filter _ _ _ (inc.banks _ m) a
      (fun v j e => ok.banks v j (of_decide_eq_true e))
  · obtain ⟨m,a,_⟩ := selected _ _ _ h.courtIn
    exact single_filter _ _ _ (inc.courts _ m) a
      (fun v j e => ok.courts v j (of_decide_eq_true e))
  intro n e
  have eq : values (bankId (Events.raw x.packet.bank)) base.amounts = [n] :=
    (singled ..).mp (h.amountIn n e)
  have m := (amount_mem _ n base.amounts).mp (by rw [eq]; exact .head _)
  exact (singled ..).mpr (one_at _ _ _ (inc.amounts _ m) (ok.amounts n e))

theorem transfer (r : Request P B) (base : Archive P)
    (h : supported rows base r early x)
    (src : Backs x.packet (timing x.packet early) x.summary ar) :
    supported rows ar r early x := by
  obtain ⟨⟨form,⟨p,q,b,hp,hq,hb,rfl⟩,g⟩,_⟩ := h
  have de := unique_hit base.journal.payments
    (fun p => decide (debtOf p = r.debt ∧ p.suretyPayment.day = r.paid)) p hp
  have court := unique_hit base.courts (fun q => decide (courtId q = r.court)) q hq
  have bank := unique_hit base.banks (fun b => decide (bankId b = r.bank)) b hb
  obtain ⟨a,c⟩ := of_decide_eq_true de
  have eq := g.1.1
  have pe : x.packet.p = p := congrArg (fun y : Intake.Desk.Form P B => y.p) eq
  have qe : x.packet.q = q := congrArg (fun y : Intake.Desk.Form P B => y.q) eq
  have be : Events.raw x.packet.bank = b := congrArg (fun y : Intake.Desk.Form P B =>
    (⟨y.bank.ledger,y.bank.rates,y.bank.loss,y.bank.established⟩ : BankEntry P)) eq
  have paid := src.paymentIn
  have banks := src.bankIn
  have courts := src.courtIn
  rw [pe,a,c] at paid
  rw [qe,of_decide_eq_true court] at courts
  rw [be,of_decide_eq_true bank] at banks
  exact ⟨⟨_,⟨p,q,b,paid,courts,banks,rfl⟩,g⟩,src⟩

end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
