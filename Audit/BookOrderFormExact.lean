import Audit.BookOrderFormAgreement
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
open Timeline Timeline.Slices Timeline.Slices.Vouchers
variable (form : Intake.Desk.Form P B) (early : Early) (x : Loaded P B)
variable (c : Claims P) (docs : List (Voucher P))

def grounds :=
  Intake.Desk.describes form (Intake.strip x.packet) ∧
  consistent x.packet rows (timing x.packet early) x.summary ∧
  Intake.raw x.path = x.packet.path ∧ PathOK x.path

theorem grounds_exact : inputs rows form early x ↔ grounds rows form early x := by
  rw [inputs,agreement,grounds]

theorem construct105 :
    (load rows form early).isSome = true ↔
      ∃ y, grounds rows form early y ∧
        ∃ d : Draft (journalOf early y) rows,
          Built y.packet rows (timing y.packet early) y.summary d ∧
          certifiedAll (fun _ : Unit => d) (fun _ => Lot.id) := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨y,e⟩
    have ok := (load_exact ..).mp e
    obtain ⟨d,h⟩ := admitted rows form early y ok
    refine ⟨y,(grounds_exact ..).mp ok,d,h,?_⟩
    apply (realization ..).mpr
    refine ⟨early (debtOf y.packet.p),?_⟩
    intro _
    change total (d.data.lots.filter (includeAt d.deal.effective
      (early (debtOf y.packet.p) ∘ Lot.id))) = d.gross
    rw [h.summary,h.transfer,h.cash]
    rfl
  rintro ⟨y,h,_⟩
  exact ⟨y,(load_exact ..).mpr ((grounds_exact ..).mpr h)⟩

end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
