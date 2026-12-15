import Audit.BookOrderArchive
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (key : I → Lot → K) (policy : Policy P)

def summary (p : ConsecutivePayments String P) (s : Summary String P)
    (m : Resale String P) (gross : Nat) : Fixed.Entry P :=
  ⟨(debtOf p,m.deal),(p.suretyPayment.day,m.paymentId,m.receiptId,m.buyer,m.effective,m.quantity),
   Summary.pool p s,gross⟩

noncomputable def proposed (i : I) :=
  summary (applyPolicy (fun i => (ds i).trial) policy i).book.p
    (ds i).data (ds i).deal (ds i).gross

theorem computed (f : K → Bool) (ok : explains ds key f) :
    Fixed.entries (chosen ds key f ok) policy = proposed ds policy := by
  funext i
  have eq : total ((ds i).data.lots.filter (includeAt (ds i).deal.effective (f ∘ key i))) =
      (ds i).gross := ok i
  change summary _ _ _ (total ((ds i).data.lots.filter
    (includeAt (ds i).deal.effective (f ∘ key i)))) = _
  rw [eq]
  rfl

variable (link : I → I → Prop)
def shared :=
  ∃ (f : K → Bool) (ok : explains ds key f),
    JointlyRealizable (Fixed.shared (chosen ds key f ok) policy link)

theorem shared_exact :
    shared ds key policy link ↔ (∃ f, explains ds key f) ∧ Fixed.consistent link (proposed ds policy) := by
  constructor
  · rintro ⟨f,ok,h⟩
    rw [Fixed.shared105,computed] at h
    exact ⟨⟨f,ok⟩,h⟩
  rintro ⟨⟨f,ok⟩,h⟩
  exact ⟨f,ok,(Fixed.shared105 ..).mpr (by rw [computed]; exact h)⟩
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
