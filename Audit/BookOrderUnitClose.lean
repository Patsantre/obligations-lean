import Audit.BookOrderUnitBalance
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
variable (paid : Settlements)
local notation "book" => allOffers vs ids gs outs start extra

def soundEntries (xs : List (Offer P)) (face : Debt String → Nat) (paid : Settlements) :=
  ∀ x ∈ xs, let d := x.debt
    (∀ z ∈ paid d, z.span.lo < z.span.hi ∧ z.span.hi ≤ face d) ∧
    live xs d x.title (prior paid d x.title.time) ⟨x.lo,x.hi⟩ =
      acquired xs d x.title ⟨x.lo,x.hi⟩

def validEntries (xs : List (Offer P)) (face : Debt String → Nat) (paid : Settlements) :=
  xs.all fun x =>
    let d := x.debt
    (paid d).all (fun z => decide (z.span.lo < z.span.hi ∧ z.span.hi ≤ face d)) &&
    decide (live xs d x.title (prior paid d x.title.time) ⟨x.lo,x.hi⟩ =
      acquired xs d x.title ⟨x.lo,x.hi⟩)

theorem sound_exact (xs : List (Offer P)) :
    validEntries xs face paid = true ↔ soundEntries xs face paid := by
  simp only [validEntries,soundEntries,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]

def close (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (ids : List I) (gs : I → DealFacts String P) (reviews : I → BookFill.Review P)
    (outs : I → Rival.Report P) (paths : I → DebtPath P) (portionId : I → String)
    (start : I → Nat) (extra : List (Offer P)) (face : Debt String → Nat) (paid : Settlements) :=
  (checkLedger j rows vs ids gs reviews outs paths portionId start extra face paid).map fun pass =>
    pass && validEntries (allOffers vs ids gs outs start extra) face paid

def balancedBook :=
  ∀ d t p, let ps := throughDate paid d t
    addUp (fun s => live book d s ps p) (titles book) + p.covered ps +
      free book d ps p = p.hi - p.lo

theorem close105 (h : filed ds policy vs) (cover : ∀ i, i ∈ ids)
    (g : ∀ i, gs i = (ds i).facts) (auth : Rival.aligned ds policy) :
    close a.journal rows vs ids gs reviews outs paths portionId start extra face paid = some true ↔
      matchesLedger ds policy vs ids gs reviews outs paths portionId start extra face paid ∧
      soundEntries book face paid ∧ reconciledUnits vs ids gs outs paths start extra paid ∧
      balancedBook vs ids gs outs start extra paid := by
  have eq (b : Option Bool) (x : Bool) :
      b.map (fun p => p && x) = some true ↔ b = some true ∧ x = true := by
    cases b <;> simp
  rw [close,eq,sound_exact,
    ledger105 ds policy vs ids gs reviews outs paths portionId start extra face paid h cover g auth]
  exact ⟨fun ⟨a,b⟩ => ⟨a,b,recorded ds policy vs ids gs reviews outs paths portionId start extra face paid cover a⟩,
    fun ⟨a,b,_⟩ => ⟨a,b⟩⟩
end Slices
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
