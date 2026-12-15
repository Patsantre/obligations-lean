import Audit.BookOrderVoucherLots
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
open Subsidiary (Portion)

variable (early : Early) (v : Input P) (t : Parsed P) (g : DealFacts String P)
  (review : BookFill.Review P) (out : Rival.Report P) (start : Nat)
def part := Portion.mk start (start + out.risk.earlier.units)
def old := min g.payment out.risk.earlier.units

def seller : Record P :=
  ⟨(v.debt,.inr g.receipt),g.received,false,.seller t.p.opening.terms.surety,
    g.payment,old g out,some (part out start)⟩

def rival : Record P :=
  ⟨(v.debt,.inr review.receipt),g.paidOn,false,.other g.third.purchaser,
    g.toRival,out.discharged - old g out,some (part out start)⟩

def issued := seller v t g out start :: rival v g review out start :: schedule early v t

def matchesRow :=
  total (firstLots v.debt early v.deal.effective t.data.lots) = t.n ∧
  old g out ≤ out.discharged ∧ out.discharged ≤ old g out + g.toRival ∧
  v.deal.effective.before g.received = true ∧ g.received.before g.paidOn = true ∧
  v.cut.before g.paidOn = false

def validRow := @decide (matchesRow early v t g out) (by unfold matchesRow; infer_instance)

theorem rowAmounts (ok : matchesRow early v t g out) :
    (seller v t g out start).credit + (rival v g review out start).credit = out.discharged ∧
    (rival v g review out start).credit ≤ g.toRival ∧
    credits (issued early v t g review out start) =
      out.discharged + (allocate (Summary.pool t.p t.data) (total t.data.lots)).toSurety := by
  obtain ⟨_,lo,hi,_⟩ := ok
  rw [issued,credits,credits,schedule_exact]
  simp only [seller,rival]
  omega

theorem priorAmounts (ok : matchesRow early v t g out) :
    credits (proceeds (P := P) v.debt early (Summary.pool t.p t.data)
      (firstLots v.debt early v.deal.effective t.data.lots)) =
      (allocate (Summary.pool t.p t.data) t.n).toSurety := by
  rw [proceeds_exact,ok.1]

end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
