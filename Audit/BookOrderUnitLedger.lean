import Audit.BookOrderUnitPaid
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
structure Posted where
  time : Moment
  beforeTiedSales : Bool
  span : Portion

abbrev Settlements := Debt String → List Posted
variable (paid : Settlements)
local notation "book" => allOffers vs ids gs outs start extra

def prior (d : Debt String) (t : Moment) :=
  ((paid d).filter fun z => z.time.before t || (decide (z.time = t) && z.beforeTiedSales)).map Posted.span
def throughDate (d : Debt String) (t : Moment) :=
  ((paid d).filter fun z => !t.before z.time).map Posted.span

def balances (i : I) (e : Fixed.Entry P) :=
  let x := main vs outs start i
  let before := prior paid x.debt x.title.time
  let after := throughDate paid x.debt (vs i).cut
  let wholeDebt := Portion.mk 0 e.pool.surety
  let piece := Portion.mk x.lo x.hi
  wholeDebt.covered before + Fixed.remaining e = e.pool.surety ∧
  live book x.debt x.title before piece = (outs i).risk.earlier.units ∧
  live book x.debt x.title after piece = (outs i).left

def balancedAt (i : I) (e : Fixed.Entry P) :=
  @decide (balances vs ids gs outs start extra paid i e)
    (by unfold balances; dsimp only; infer_instance)

def checkLedger (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (ids : List I) (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
    (outs : I → Rival.Report P) (paths : I → DebtPath P) (portionId : I → String)
    (start : I → Nat) (extra : List (Offer P)) (face : Debt String → Nat) (paid : Settlements) :=
  (auditUnits j rows vs ids gs reviews outs paths portionId start extra face).map fun pass =>
    pass && ids.all fun i => (entry j rows vs i).any
      (balancedAt vs ids gs outs start extra paid i)

def matchesLedger :=
  (Rival.whole ds policy vs ids reviews outs paths ∧ Rival.common vs ids gs reviews outs portionId) ∧
  fitsArchive vs ids gs outs portionId start extra face (proposed ds policy) ∧
  ∀ i, balances vs ids gs outs start extra paid i (proposed ds policy i)

theorem ledger105 (h : filed ds policy vs) (cover : ∀ i, i ∈ ids)
    (g : ∀ i, gs i = (ds i).facts) (auth : Rival.aligned ds policy) :
    checkLedger a.journal rows vs ids gs reviews outs paths portionId start extra face paid = some true ↔
      matchesLedger ds policy vs ids gs reviews outs paths portionId start extra face paid := by
  have eq (b : Option Bool) (x : Bool) :
      b.map (fun p => p && x) = some true ↔ b = some true ∧ x = true := by
    cases b <;> simp
  rw [checkLedger,eq,units105 ds policy vs ids gs reviews outs paths portionId start extra face h cover g auth]
  simp only [matchesLedger,List.all_eq_true,entry_eq ds policy vs h,Option.any,
    balancedAt,decide_eq_true_eq,and_assoc]
  exact ⟨fun ⟨a,b,c,k⟩ => ⟨a,b,c,fun i => k i (cover i)⟩,
    fun ⟨a,b,c,k⟩ => ⟨a,b,c,fun i _ => k i⟩⟩
end Slices
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
