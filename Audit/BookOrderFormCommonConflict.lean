import Audit.BookOrderFormCommonSearch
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

theorem amount_read (h : supported rows ar r early x) (n : Int) (reported : r.difference = some n) :
    Events.amountAt ar r.bank = some n := by
  obtain ⟨⟨form,⟨p,q,b,_,_,found,rfl⟩,g⟩,src⟩ := h
  have eq := g.1.1
  have be : Events.raw x.packet.bank = b := congrArg (fun y : Intake.Desk.Form P B =>
    (⟨y.bank.ledger,y.bank.rates,y.bank.loss,y.bank.established⟩ : BankEntry P)) eq
  have de : x.packet.difference = r.difference :=
    congrArg (fun y : Intake.Desk.Form P B => y.difference) eq
  have key := unique_hit ar.banks (fun b => decide (bankId b = r.bank)) b found
  have read := src.amountIn n (de.trans reported)
  rw [be,of_decide_eq_true key] at read
  exact read

variable (req : I → Request P B) (i j : I) (a b : Int)
theorem conflict (key : (req i).bank = (req j).bank)
    (left : (req i).difference = some a) (right : (req j).difference = some b) (ne : a ≠ b) :
    ¬∃ ar : Archive P, ∃ xs, complete rows ar req early xs := by
  rintro ⟨db,ys,ok⟩
  have one := amount_read rows db _ early _ (ok i) a left
  have two := amount_read rows db _ early _ (ok j) b right
  rw [key,two] at one
  exact ne (Option.some.inj one.symm)

theorem same_payment (xs : I → Loaded P B) (h : complete rows ar req early xs)
    (debt : (req i).debt = (req j).debt) (day : (req i).paid = (req j).paid) :
    (xs i).packet.p = (xs j).packet.p := by
  have atKey (k : I) : payment ar.journal (req k).debt (req k).paid = some (xs k).packet.p := by
    obtain ⟨form,⟨p,q,bank,found,_,_,rfl⟩,g⟩ := (h k).1
    have pe : (xs k).packet.p = p := congrArg (fun y : Intake.Desk.Form P B => y.p) g.1.1
    rw [pe,found]
  have e := atKey i
  rw [debt,day,atKey j] at e
  exact (Option.some.inj e).symm

end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
