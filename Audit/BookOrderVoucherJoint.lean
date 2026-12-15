import Audit.BookOrderVoucherTrace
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

local notation "book" => allOffers vs ids gs outs start extra
local notation "paid" => ledger docs

def audit (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (ids : List I) (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
    (outs : I → Rival.Report P) (paths : I → DebtPath P) (portionId : I → String)
    (start : I → Nat) (extra : List (Offer P)) (face : DebtId → Nat)
    (early : Early) (docs : List (Voucher P)) :=
  (close j rows vs ids gs reviews outs paths portionId start extra face (ledger docs)).map fun pass =>
    pass && read j rows vs ids gs reviews outs start face early docs

def documented :=
  matchesLedger ds policy vs ids gs reviews outs paths portionId start extra face paid ∧
  soundEntries book face paid ∧ reconciledUnits vs ids gs outs paths start extra paid ∧
  balancedBook vs ids gs outs start extra paid ∧
  requirements vs ids gs reviews outs start face early docs (snapshot ds policy) ∧
  traced vs ids gs reviews outs start early docs (snapshot ds policy)

theorem documents105 (h : filed ds policy vs) (cover : ∀ i, i ∈ ids)
    (g : ∀ i, gs i = (ds i).facts) (auth : Rival.aligned ds policy) :
    audit a.journal rows vs ids gs reviews outs paths portionId start extra face early docs = some true ↔
      documented ds policy vs ids gs reviews outs paths portionId start extra face early docs := by
  have eq (b : Option Bool) (x : Bool) :
      b.map (fun p => p && x) = some true ↔ b = some true ∧ x = true := by
    cases b <;> simp
  rw [audit,eq,close105 ds policy vs ids gs reviews outs paths portionId start extra face paid h cover g auth,
    read_exact ds policy vs ids gs reviews outs start face early docs h cover]
  exact ⟨fun ⟨⟨a,b,c,d⟩,e⟩ => ⟨a,b,c,d,e,trace vs ids gs reviews outs start face early docs _ e⟩,
    fun ⟨a,b,c,d,e,_⟩ => ⟨⟨a,b,c,d⟩,e⟩⟩
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
