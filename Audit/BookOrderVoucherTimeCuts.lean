import Audit.BookOrderVoucherLayouts
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
open Subsidiary (Portion)

open PortionPartitionConsistency
namespace Distribution
variable (face : DebtId → Nat) (v : Voucher P) (docs : List (Voucher P))

def slice (keep : Moment → Bool → Bool) (d : DebtId) :=
  (((ledger docs) d).filter fun z => keep z.time z.beforeTiedSales).map Posted.span

theorem on_slice (keep : Moment → Bool → Bool) (d : DebtId) (u : Nat) :
    touched (slice docs keep d) u = true ↔
      ∃ x ∈ docs, x.ref.key.1 = d ∧ keep x.ref.time x.ref.early = true ∧ covers x u := by
  simp only [touched,slice,List.any_eq_true,List.mem_map,List.mem_filter,origin]
  constructor
  · rintro ⟨_,⟨_,⟨⟨x,m,e,p,n,rfl⟩,a⟩,rfl⟩,b⟩
    exact ⟨x,m,e,a,(hit_iff ..).mp (List.any_eq_true.mpr ⟨p,n,b⟩)⟩
  rintro ⟨x,m,e,a,b⟩
  obtain ⟨p,n,h⟩ := List.any_eq_true.mp ((hit_iff ..).mpr b)
  exact ⟨p,⟨asPosted x p,⟨⟨x,m,e,p,n,rfl⟩,a⟩,rfl⟩,h⟩

theorem same_slice (ok : clean face docs) (keep : Moment → Bool → Bool) (d : DebtId) (u : Nat) :
    touched (slice (canonical face docs) keep d) u = touched (slice docs keep d) u := by
  apply Bool.eq_iff_iff.mpr
  rw [on_slice,on_slice]
  constructor
  · rintro ⟨x,m,e,a,b⟩
    obtain ⟨y,n,rfl⟩ := List.mem_map.mp m
    exact ⟨y,n,e,a,(same_hit face y (ok.1 y n) u).mp b⟩
  rintro ⟨y,n,e,a,b⟩
  exact ⟨normalize face y,List.mem_map_of_mem _ n,e,a,(same_hit face y (ok.1 y n) u).mpr b⟩

theorem same_live (xs : List (Offer P)) (d : DebtId) (t : Title P) (p : Portion)
    (ys zs : List Portion) (eq : ∀ u, touched ys u = touched zs u) :
    live xs d t ys p = live xs d t zs p := by
  have e (rs : List Portion) : p.covered (ys ++ rs) = p.covered (zs ++ rs) := by
    apply volume_eq
    intro u
    unfold touched
    rw [any_append,any_append,eq]
  rw [live,live,e,e]

theorem before_eq (ok : clean face docs) (d : DebtId) (t : Moment) (u : Nat) :
    touched (prior (ledger (canonical face docs)) d t) u = touched (prior (ledger docs) d t) u :=
  same_slice face docs ok (fun time early => time.before t || (decide (time = t) && early)) d u

theorem after_eq (ok : clean face docs) (d : DebtId) (t : Moment) (u : Nat) :
    touched (throughDate (ledger (canonical face docs)) d t) u =
      touched (throughDate (ledger docs) d t) u :=
  same_slice face docs ok (fun time _ => !t.before time) d u

end Distribution
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
