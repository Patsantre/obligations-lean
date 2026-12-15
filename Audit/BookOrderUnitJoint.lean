import Audit.BookOrderUnitTotal
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices
open Rival
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P)
    (vs : I → Input P) (ids : List I)
variable (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
  (outs : I → Rival.Report P)
variable (paths : I → DebtPath P) (portionId : I → String)
variable (start : I → Nat) (extra : List (Offer P)) (face : Debt String → Nat)

open Subsidiary (Portion)
open PortionPartitionConsistency

theorem limit (p : Portion) (ys : List Portion) : p.covered ys ≤ p.hi - p.lo := by
  rw [covered_exact]
  generalize p.hi - p.lo = n
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [unitSum]; split <;> omega

def kept (xs : List (Offer P)) (d : Debt String) (p : Portion) :=
  p.hi - p.lo - p.covered (regions xs d (fun _ => true))

def conserved (xs : List (Offer P)) :=
  ∀ d p, addUp (fun s => acquired xs d s p) (titles xs) + kept xs d p = p.hi - p.lo

theorem conserved_of_possible (xs pins : List (Offer P))
    (ok : possible xs pins face) : conserved xs := by
  obtain ⟨_,_,f,auth,complete,_⟩ := ok
  have eq := canonical xs f auth
  subst f
  intro d p
  rw [all_amounts xs d complete,kept]
  exact Nat.add_sub_of_le (limit _ _)

local notation "offers" => allOffers vs ids gs outs start extra

def delivered :=
  ∀ i, let x := main vs outs start i
    acquired offers x.debt x.title ⟨x.lo,x.hi⟩ = (outs i).risk.earlier.units

theorem delivery (cover : ∀ i, i ∈ ids) (es : I → Fixed.Entry P)
    (ok : fitsArchive vs ids gs outs portionId start extra face es) :
    delivered vs ids gs outs start extra := by
  obtain ⟨_,_,_,_,_,f,auth,_,grants⟩ := ok
  have eq := canonical _ _ auth
  subst f
  intro i
  have hit := grants _ (List.mem_map_of_mem (main vs outs start) (cover i))
  have amount := complete_amount _ _ hit.2
  exact amount.trans (Nat.add_sub_cancel_left _ _)

theorem award105 (h : filed ds policy vs) (cover : ∀ i, i ∈ ids)
    (g : ∀ i, gs i = (ds i).facts) (auth : Rival.aligned ds policy) :
    auditUnits a.journal rows vs ids gs reviews outs paths portionId start extra face = some true ↔
      (Rival.whole ds policy vs ids reviews outs paths ∧ Rival.common vs ids gs reviews outs portionId) ∧
      fitsArchive vs ids gs outs portionId start extra face (proposed ds policy) ∧
      conserved offers ∧ delivered vs ids gs outs start extra := by
  rw [units105 ds policy vs ids gs reviews outs paths portionId start extra face h cover g auth]
  exact ⟨fun ⟨w,ok⟩ => ⟨w,ok,conserved_of_possible face _ _ ok.2.2.2,
    delivery vs ids gs outs portionId start extra face cover _ ok⟩,fun h => ⟨h.1,h.2.1⟩⟩
end Slices
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
