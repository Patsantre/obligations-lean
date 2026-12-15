import Audit.BookOrderFormCommonSheet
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
variable (ar : Archive P) (req : I → Request P B) (early : Early)
  (xs : I → Loaded P B) (ds : I → Draft ar rows)

def replaceAmounts (ts : Sheet P) := {ar with amounts := ts}

def individually := ∀ i, ∃ ts, supported rows (replaceAmounts ar ts) (req i) early (xs i)

theorem agree (h : complete rows ar req early xs) : compatible req := by
  intro i j a b key left right
  have one := amount_read rows ar _ early _ (h i) a left
  rw [key,amount_read rows ar _ early _ (h j) b right] at one
  exact Option.some.inj one.symm

variable (ids : List I) (cover : ∀ i, i ∈ ids)
theorem merge_exact (cover : ∀ i, i ∈ ids) :
    complete rows (merge ar req ids) req early xs ↔
      individually rows ar req early xs ∧ compatible req := by
  constructor
  · intro h
    exact ⟨fun i => ⟨(merge ar req ids).amounts,h i⟩,agree _ _ _ _ _ h⟩
  rintro ⟨single,ok⟩ i
  obtain ⟨ts,⟨form,⟨p,q,b,hp,hq,hb,rfl⟩,g⟩,src⟩ := single i
  refine ⟨⟨_,⟨p,q,b,hp,hq,hb,rfl⟩,g⟩,
    src.paymentIn,src.saleIn,src.bankIn,src.courtIn,?_⟩
  intro n reported
  have be : Events.raw (xs i).packet.bank = b := congrArg (fun y : Intake.Desk.Form P B =>
    (⟨y.bank.ledger,y.bank.rates,y.bank.loss,y.bank.established⟩ : BankEntry P)) g.1.1
  have de : (xs i).packet.difference = (req i).difference :=
    congrArg (fun y : Intake.Desk.Form P B => y.difference) g.1.1
  have key := unique_hit ar.banks (fun b => decide (bankId b = (req i).bank)) b hb
  rw [be,of_decide_eq_true key]
  exact merged ar req ids cover ok i n (de.symm.trans reported)

theorem merge105 :
    ((gather rows (merge ar req ids) req early ids cover).isSome = true ↔ ∃ ts, ∃ ys, complete rows (replaceAmounts ar ts) req early ys) := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨ys,e⟩
    exact ⟨(merge ar req ids).amounts,ys,(gather_exact ..).mp e⟩
  rintro ⟨ts,ys,h⟩
  exact ⟨ys,(gather_exact ..).mpr ((merge_exact _ _ _ _ _ _ cover).mpr
    ⟨fun i => ⟨ts,h i⟩,agree _ _ _ _ _ h⟩)⟩

end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
