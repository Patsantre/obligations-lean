import Audit.BookOrderVoucherPreserve
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
open Subsidiary (Portion)

open PortionPartitionConsistency
namespace Distribution

def solutions (face : DebtId → Nat) (rs : List (Record P))
    (accept : List (Voucher P) → Option Bool) :=
  (layouts face rs).filter fun xs => decide (accept xs = some true)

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

local notation "results" => solutions face (docs.map Voucher.ref) test

theorem represents (h : filed ds policy vs) (cover : ∀ i, i ∈ ids)
    (g : ∀ i, gs i = (ds i).facts) (auth : Rival.aligned ds policy) (pass : done) (order : scheduled ds policy vs ids early) :
    norm ∈ results ∧ (∀ d t u, touched (throughDate (ledger norm) d t) u =
      touched (throughDate (ledger docs) d t) u) ∧
    ∀ x ∈ docs, ∃ y ∈ norm, y.ref = x.ref ∧ ∀ u, covers y u ↔ covers x u := by
  have ok := pass.2.2.2.2.1.1
  refine ⟨List.mem_filter.mpr ⟨generated face docs ok.1,decide_eq_true ?_⟩,
    after_eq face docs ok,?_⟩
  · exact (verify105 ds policy vs ids gs reviews outs paths portionId start extra face early norm h cover g auth).mpr
      ⟨preserve ds policy vs ids gs reviews outs paths portionId start extra face early docs cover pass,order⟩
  intro x m
  exact ⟨normalize face x,List.mem_map_of_mem _ m,rfl,same_hit face x (ok.1 x m)⟩

theorem search105 (h : filed ds policy vs) (cover : ∀ i, i ∈ ids)
    (g : ∀ i, gs i = (ds i).facts) (auth : Rival.aligned ds policy) (rs : List (Record P)) :
    (∃ xs, xs ∈ solutions face rs test) ↔
      ∃ xs, xs.map Voucher.ref = rs ∧
        documented ds policy vs ids gs reviews outs paths portionId start extra face early xs ∧ scheduled ds policy vs ids early := by
  constructor
  · rintro ⟨xs,m⟩
    obtain ⟨mem,yes⟩ := List.mem_filter.mp m
    exact ⟨xs,outputs face xs rs mem,(verify105 ds policy vs ids gs reviews outs paths portionId start extra face early xs h cover g auth).mp
      (of_decide_eq_true yes)⟩
  rintro ⟨xs,rfl,pass,order⟩
  exact ⟨_,(represents ds policy vs ids gs reviews outs paths portionId start extra face early xs h cover g auth pass order).1⟩

end Distribution
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
