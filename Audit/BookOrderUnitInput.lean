import Audit.BookOrderUnitBook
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

def main (i : I) : Offer P :=
  let g := (outs i).risk.earlier
  ⟨(vs i).debt,start i,start i + g.units,⟨g.deal,g.recipient,g.time⟩⟩

def other (i : I) : Offer P :=
  {main vs outs start i with title := ⟨(gs i).rival,(gs i).third.purchaser,(gs i).third.acquired⟩}

def sales := ids.map (main vs outs start)
def allOffers := sales vs ids outs start ++ (ids.map (other vs gs outs start) ++ extra)

def byContract := ids.map fun i => (((vs i).debt,(vs i).deal.deal),main vs outs start i)
def byLabel := ids.map fun i => (((vs i).debt,portionId i),main vs outs start i)

def fitsArchive (es : I → Fixed.Entry P) :=
  (∀ i, (es i).pool.surety = face (vs i).debt) ∧
  Rival.Table.coherent (byContract vs ids outs start) ∧
  Rival.Table.coherent (byLabel vs ids outs portionId start) ∧
  possible (allOffers vs ids gs outs start extra) (sales vs ids outs start) face

def geometry (es : I → Option (Fixed.Entry P)) :=
  ids.all (fun i => (es i).any (fun e => decide (e.pool.surety = face (vs i).debt))) &&
  (Rival.Table.test (byContract vs ids outs start) &&
  (Rival.Table.test (byLabel vs ids outs portionId start) &&
  verify (allOffers vs ids gs outs start extra) (sales vs ids outs start) face))

theorem geometry_exact (h : filed ds policy vs) (cover : ∀ i, i ∈ ids) :
    geometry vs ids gs outs portionId start extra face (entry a.journal rows vs) = true ↔
      fitsArchive vs ids gs outs portionId start extra face (proposed ds policy) := by
  simp only [geometry,fitsArchive,List.all_eq_true,entry_eq ds policy vs h,Option.any,
    decide_eq_true_eq,Bool.and_eq_true,Rival.Table.exact_test,exact_book]
  exact and_congr_left (fun _ => ⟨fun f i => f i (cover i),fun f i _ => f i⟩)

def auditUnits (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (ids : List I) (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
    (outs : I → Rival.Report P) (paths : I → DebtPath P) (portionId : I → String)
    (start : I → Nat) (extra : List (Offer P)) (face : Debt String → Nat) :=
  (crossCheck j rows vs ids gs reviews outs paths portionId).map fun pass =>
    pass && geometry vs ids gs outs portionId start extra face (entry j rows vs)

theorem units105 (h : filed ds policy vs) (cover : ∀ i, i ∈ ids)
    (g : ∀ i, gs i = (ds i).facts) (auth : Rival.aligned ds policy) :
    auditUnits a.journal rows vs ids gs reviews outs paths portionId start extra face = some true ↔
      (Rival.whole ds policy vs ids reviews outs paths ∧ Rival.common vs ids gs reviews outs portionId) ∧
      fitsArchive vs ids gs outs portionId start extra face (proposed ds policy) := by
  rw [← common105 ds policy vs ids gs reviews outs paths portionId h cover g auth,
    ← geometry_exact ds policy vs ids gs outs portionId start extra face h cover]
  unfold auditUnits
  cases crossCheck a.journal rows vs ids gs reviews outs paths portionId <;> simp
end Slices
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
