import Audit.BookOrderVoucherTimeCuts
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
open Subsidiary (Portion)

open PortionPartitionConsistency
namespace Distribution
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P)
    (vs : I → Input P) (ids : List I)
variable (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
  (outs : I → Rival.Report P)
variable (paths : I → DebtPath P) (portionId : I → String)
variable (start : I → Nat) (extra : List (Offer P)) (face : Debt String → Nat)
variable (early : Early) (docs : List (Voucher P))
local notation "done" => documented ds policy vs ids gs reviews outs paths portionId start extra face early docs

local notation "book" => allOffers vs ids gs outs start extra
local notation "norm" => canonical face docs
local notation "test" => verify a.journal rows vs ids gs reviews outs paths portionId start extra face early

theorem preserve (cover : ∀ i, i ∈ ids) (pass : done) :
    documented ds policy vs ids gs reviews outs paths portionId start extra face early norm := by
  obtain ⟨⟨whole,fit,bal⟩,sound,_,_,⟨ok,inc,rowsOk⟩,_⟩ := pass
  have ledgerOk : matchesLedger ds policy vs ids gs reviews outs paths portionId start extra face
      (ledger norm) := by
    refine ⟨whole,fit,?_⟩
    intro i
    unfold balances
    dsimp only
    rw [volume_eq _ _ (before_eq face docs ok _ _),
      same_live _ _ _ _ _ _ (before_eq face docs ok _ _),
      same_live _ _ _ _ _ _ (after_eq face docs ok _ _)]
    exact bal i
  have req : requirements vs ids gs reviews outs start face early norm (snapshot ds policy) := by
    refine ⟨canonical_clean face docs ok,?_,rowsOk⟩
    intro r
    rw [inc r]
    change (∃ x ∈ docs, x.ref = r) ↔ ∃ x ∈ norm, x.ref = r
    exact (List.mem_map.symm.trans ((refs face docs) ▸ Iff.rfl)).trans List.mem_map
  obtain ⟨recOk,balOk⟩ := recorded ds policy vs ids gs reviews outs paths portionId start extra face
    (ledger norm) cover ledgerOk
  refine ⟨ledgerOk,?_,recOk,balOk,req,trace vs ids gs reviews outs start face early norm _ req⟩
  intro x m
  refine ⟨?_,?_⟩
  · intro z n
    obtain ⟨w,i,d,p,j,rfl⟩ := (origin ..).mp n
    have q := ((canonical_clean face docs ok).1 w i).2.2 p j
    rw [← d]
    exact ⟨q.1,q.2.1.2⟩
  dsimp only
  rw [same_live _ _ _ _ _ _ (before_eq face docs ok _ _)]
  exact (sound x m).2

end Distribution
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
