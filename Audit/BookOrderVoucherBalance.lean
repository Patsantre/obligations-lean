import Audit.BookOrderVoucherTotal
import Audit.BookOrderVoucherFinal
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P)
    (vs : I → Input P) (ids : List I)
variable (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
  (outs : I → Rival.Report P)
variable (paths : I → DebtPath P) (portionId : I → String)
variable (start : I → Nat) (extra : List (Offer P)) (face : Debt String → Nat)
open Subsidiary (Portion)
variable (early : Early) (docs : List (Voucher P))
local notation "keysAt" => keyOf vs (reference ∘ vs)
local notation "done" => documented ds policy vs ids gs reviews outs paths portionId start extra face early docs

local notation "book" => allOffers vs ids gs outs start extra

def conserved := ∀ d t,
  let ps := throughDate (ledger docs) d t
  let p := domain face d
  addUp (fun s => live book d s ps p) (titles book) +
    totalCredit docs d t + free book d ps p = face d

theorem actual_balance (ok : done) : conserved vs ids gs outs start extra face docs := by
  intro d t
  dsimp only
  rw [total_exact face docs d t ok.2.2.2.2.1.1]
  exact (ok.2.2.2.1 d t (domain face d)).trans (Nat.sub_zero _)

theorem accounting105 (h : filed ds policy vs) (cover : ∀ i, i ∈ ids)
    (g : ∀ i, gs i = (ds i).facts) (auth : Rival.aligned ds policy) :
    verify a.journal rows vs ids gs reviews outs paths portionId start extra face early docs = some true ↔
      done ∧ scheduled ds policy vs ids early ∧ conserved vs ids gs outs start extra face docs := by
  rw [verify105 ds policy vs ids gs reviews outs paths portionId start extra face early docs h cover g auth]
  exact ⟨fun ⟨a,b⟩ => ⟨a,b,actual_balance ds policy vs ids gs reviews outs paths portionId start extra face early docs a⟩,
    fun ⟨a,b,_⟩ => ⟨a,b⟩⟩
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
