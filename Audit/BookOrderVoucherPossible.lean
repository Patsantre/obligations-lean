import Audit.BookOrderVoucherSearch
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

def amountAt (d : DebtId) (t : Moment) (p : Portion) (xs : List (Voucher P)) :=
  p.covered (throughDate (ledger xs) d t)

def amounts (xs : List (List (Voucher P))) (d : DebtId) (t : Moment) (p : Portion) :=
  OrderAudit.distinct (xs.map (amountAt d t p))

theorem possible105 (h : filed ds policy vs) (cover : ∀ i, i ∈ ids)
    (g : ∀ i, gs i = (ds i).facts) (auth : Rival.aligned ds policy) (rs : List (Record P)) (d : DebtId) (t : Moment)
    (p : Portion) (n : Nat) :
    n ∈ amounts (solutions face rs test) d t p ↔
      ∃ xs, xs.map Voucher.ref = rs ∧
        documented ds policy vs ids gs reviews outs paths portionId start extra face early xs ∧ scheduled ds policy vs ids early ∧
        amountAt d t p xs = n := by
  rw [amounts,OrderAudit.member,List.mem_map]
  constructor
  · rintro ⟨xs,m,e⟩
    obtain ⟨mem,yes⟩ := List.mem_filter.mp m
    obtain ⟨pass,order⟩ := (verify105 ds policy vs ids gs reviews outs paths portionId start extra face early xs h cover g auth).mp
      (of_decide_eq_true yes)
    exact ⟨xs,outputs face xs rs mem,pass,order,e⟩
  rintro ⟨xs,rfl,pass,order,rfl⟩
  obtain ⟨m,eq,_⟩ := represents ds policy vs ids gs reviews outs paths portionId start extra face early xs h cover g auth pass order
  exact ⟨_,m,volume_eq _ _ (eq d t) p⟩

end Distribution
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
