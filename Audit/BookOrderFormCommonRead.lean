import Audit.BookOrderFormCommonLinks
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

local notation "pay" => x.packet
local notation "event" => rowAt x.packet.p x.packet.day x.packet.transfer (timing pay early) x.summary

def remaining :=
  (Events.saleAt ar.journal (debtOf x.packet.p) x.packet.cut x.packet.day).any
    (fun v => sameSale v event) &&
  match x.packet.difference with
  | none => true
  | some n => decide (Events.amountAt ar (bankId (Events.raw x.packet.bank)) = some n)

def fetch :=
  (expand ar r).bind fun form =>
  (load rows form early).bind fun data =>
    if remaining ar early data then some data else none

def supported :=
  (∃ form, lookup ar r form ∧ grounds rows form early x) ∧
  Backs pay (timing pay early) x.summary ar

theorem fetch_exact : fetch rows ar r early = some x ↔ supported rows ar r early x := by
  have sale : (Events.saleAt ar.journal (debtOf x.packet.p) x.packet.cut x.packet.day).any
      (fun v => sameSale v event) = true ↔
      Events.saleAt ar.journal (debtOf x.packet.p) x.packet.cut x.packet.day = some event := by
    cases Events.saleAt ar.journal (debtOf x.packet.p) x.packet.cut x.packet.day <;>
      simp [Option.any,sameSale_exact]
  have difference : (match x.packet.difference with
      | none => true
      | some n => decide (Events.amountAt ar (bankId (Events.raw x.packet.bank)) = some n)) = true ↔
      ∀ n, x.packet.difference = some n → Events.amountAt ar (bankId (Events.raw x.packet.bank)) = some n := by
    cases x.packet.difference <;> simp
  simp only [fetch,Option.bind_eq_some,expand_exact,load_exact]
  constructor
  · rintro ⟨form,h,y,g,k⟩
    split at k
    · rename_i pass
      cases k
      obtain ⟨a,b,c⟩ := links rows ar r early x form h g
      rw [remaining,Bool.and_eq_true,sale,difference] at pass
      exact ⟨⟨form,h,(grounds_exact ..).mp g⟩,a,pass.1,c,b,pass.2⟩
    contradiction
  rintro ⟨⟨form,h,g⟩,k⟩
  refine ⟨form,h,x,(grounds_exact ..).mpr g,if_pos ?_⟩
  rw [remaining,Bool.and_eq_true,sale,difference]
  exact ⟨k.saleIn,k.amountIn⟩

theorem construct (h : supported rows ar r early x) :
    ∃ d : Draft ar rows, Built pay rows (timing pay early) x.summary d := by
  obtain ⟨⟨form,_,g⟩,k⟩ := h
  have inp := (grounds_exact ..).mpr g
  exact buildIn _ _ _ _ k inp.1.2.2 inp.2.1

end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
