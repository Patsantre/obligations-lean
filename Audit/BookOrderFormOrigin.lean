import Audit.BookOrderFormGate
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

local notation "A" => archive z o s
local notation "K" => bankId (Events.raw z.bank)
local notation "sale" => rowAt z.p z.day z.transfer o s

theorem bank : Events.bankAt A K = some (Events.raw z.bank) := by
  simp [Events.bankAt,archive,Events.unique]

theorem court : courtAt A (courtId z.q) = some z.q := by
  simp [courtAt,archive,Events.unique]

theorem amount (n : Int) (h : z.difference = some n) : amountAt A K = some n := by
  simp [amountAt,archive,List.filterMap,h,Events.unique]

theorem paid : payment (A).journal (debtOf z.p) z.p.suretyPayment.day = some z.p := by
  simp [payment,archive,Events.unique]

theorem sold (h : Events.available (debtOf z.p) z.cut z.day sale = true) :
    Events.saleAt (A).journal (debtOf z.p) z.cut z.day = some sale := by
  simp [Events.saleAt,archive,h,Events.unique]

variable {a : Archive P}

structure Backs (a : Archive P) : Prop where
  paymentIn : payment a.journal (debtOf z.p) z.p.suretyPayment.day = some z.p
  saleIn : Events.saleAt a.journal (debtOf z.p) z.cut z.day = some sale
  bankIn : Events.bankAt a K = some (Events.raw z.bank)
  courtIn : courtAt a (courtId z.q) = some z.q
  amountIn : ∀ n, z.difference = some n → amountAt a K = some n

structure Built (d : Draft a rows) : Prop where
  summary : d.data = s
  transfer : d.deal = z.transfer
  cash : d.gross = proceeds z o s
  facts : d.facts = z.deal
  filedAt : ∀ f, filed (fun _ : Unit => d) f (fun _ => fields z)
  risk : ∀ f, Timeline.Rival.aligned (fun _ : Unit => d) f

theorem convert {r : Profile} (eq : r = sarbash) (x : Issue a rows r)
    (data : x.data = s) (deal : x.deal = z.transfer) (facts : x.facts = z.deal)
    (order : x.order = o) (q : x.trial.q = z.q)
    (ok : Backs z o s a)
    (link : ∀ n h, let b := (x.trial.compile n h).book
      b.p = z.p ∧ b.cut = z.cut ∧ b.day = z.day ∧
      query b [] (titleRoot .risk) = Timeline.Rival.riskQuestion
        ⟨z.p,initial z.p z.transfer o s,z.transfer,s.first.sold.day,z.cut,z.deal⟩) :
    ∃ d : Draft a rows, Built z rows o s d := by
  subst r
  refine ⟨forget x,data,deal,?_,facts,?_,?_⟩
  · dsimp only [forget,proceeds]; rw [data,deal,order]
  · intro f i
    obtain ⟨p,c,t,_⟩ := link _ (selection _ x.trial.valid (f (courtId x.trial.q))).1
    dsimp only [applyPolicy,forget]
    rw [p,c,t,q,data,deal,order]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,ok.saleIn.trans (congrArg some (row_eq (fields z) id z.p s o))⟩
  intro f i
  obtain ⟨p,c,_,risk⟩ := link _ (selection _ x.trial.valid (f (courtId x.trial.q))).1
  unfold Timeline.Rival.source
  dsimp only [applyPolicy,forget]
  rw [risk,p,c,data,deal,order,facts]
  simp only [initial,portionAt,split_exact]

end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
