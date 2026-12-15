import Audit.BookOrderVoucherCells
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
open Subsidiary (Portion)

open PortionPartitionConsistency
namespace Distribution
variable (face : DebtId → Nat) (v : Voucher P) (docs : List (Voucher P))

def canonical := docs.map (normalize face)

theorem refs : (canonical face docs).map Voucher.ref = docs.map Voucher.ref := by
  simp [canonical,List.map_map,Function.comp_def,normalize]

theorem canonical_clean (ok : clean face docs) : clean face (canonical face docs) := by
  refine ⟨?_,?_,?_⟩
  · intro w m
    obtain ⟨x,n,rfl⟩ := List.mem_map.mp m
    exact normalized face x (ok.1 x n)
  · obtain ⟨f,h⟩ := ok.2.1
    refine ⟨fun k => (f k).map (normalize face),?_⟩
    intro pair m
    obtain ⟨x,n,rfl⟩ := List.mem_map.mp m
    obtain ⟨y,o,rfl⟩ := List.mem_map.mp n
    have e : f y.ref.key = some y := h _ (List.mem_map_of_mem _ o)
    change (f y.ref.key).map _ = _
    rw [e]; rfl
  intro x m y n u d a b
  obtain ⟨s,i,rfl⟩ := List.mem_map.mp m
  obtain ⟨t,j,rfl⟩ := List.mem_map.mp n
  exact ok.2.2 s i t j u d ((same_hit face s (ok.1 s i) u).mp a)
    ((same_hit face t (ok.1 t j) u).mp b)

def layouts : List (Record P) → List (List (Voucher P))
  | [] => [[]]
  | r :: rs =>
    let tail := layouts rs
    (pick (face r.key.1) r.credit).bind fun ps =>
      tail.map fun rest => ⟨r,ps⟩ :: rest

theorem outputs (rs : List (Record P)) (h : docs ∈ layouts face rs) :
    docs.map Voucher.ref = rs := by
  induction rs generalizing docs with
  | nil =>
    simp [layouts] at h
    rw [h]; rfl
  | cons r rs ih =>
    rw [layouts] at h
    obtain ⟨ps,_,n⟩ := (Composition.member_bind ..).mp h
    obtain ⟨xs,m,rfl⟩ := List.mem_map.mp n
    rw [List.map_cons,ih xs m]

theorem generated (ok : ∀ x ∈ docs, proper face x) :
    canonical face docs ∈ layouts face (docs.map Voucher.ref) := by
  induction docs with
  | nil => exact .head _
  | cons x xs ih =>
    rw [List.map_cons,layouts]
    exact (Composition.member_bind ..).mpr ⟨_,chosen face x (ok x (.head _)),
      List.mem_map_of_mem _ (ih (fun _ m => ok _ (.tail _ m)))⟩

end Distribution
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
