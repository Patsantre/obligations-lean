import Audit.BookOrderVoucherTotals
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
open Subsidiary (Portion)

open ChargeTests BookSanctionTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def alternate := [lotARecord,lotBRecord,{previous with spans := [⟨350,450⟩]},
  {subsequent with spans := [⟨200,350⟩]}]

variable (delta : Observed)

def blind (recover : List (Record String) → DebtId → Nat → Key) :=
  ∀ docs, checkAll delta docs = some true →
  ∀ v ∈ docs, ∀ u, covers v u → recover (docs.map Voucher.ref) v.ref.key.1 u = v.ref.key

theorem alternate_ok : checkAll delta alternate = some true := by rfl

theorem no_recovery : ¬∃ recover, blind delta recover := by
  rintro ⟨recover,h⟩
  have a := h standard (swap_counterexample delta).2.1 previous
    (.tail _ (.tail _ (.head _))) 200 ⟨⟨200,300⟩,.head _,by decide,by decide⟩
  have b := h alternate (alternate_ok delta) {subsequent with spans := [⟨200,350⟩]}
    (.tail _ (.tail _ (.tail _ (.head _)))) 200 ⟨⟨200,350⟩,.head _,by decide,by decide⟩
  have eq : previous.ref.key = subsequent.ref.key := a.symm.trans b
  exact (by decide : previous.ref.key ≠ subsequent.ref.key) eq
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
