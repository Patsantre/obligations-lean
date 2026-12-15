import Audit.BookOrderReference
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P)
    (vs : I → Input P) (edge : I → I → Bool)

def audit (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P)
    (edge : I → I → Bool) (ids : List I) :=
  checkAll j rows vs (reference ∘ vs) edge ids

theorem same_assignment (h : filed ds policy vs) (i l : I) :
    reference (vs i) = reference (vs l) ↔
      (proposed ds policy i).key = (proposed ds policy l).key := by
  rw [identity,(h i).1,(h l).1,(h i).2.2.2.2.2.1,(h l).2.2.2.2.2.1]
  simp only [proposed,summary,Prod.mk.injEq]

theorem automatic105 (h : filed ds policy vs) (ids : List I) (cover : ∀ i, i ∈ ids) :
    audit a.journal rows vs edge ids = some true ↔ complete105 ds policy vs (reference ∘ vs) edge :=
  finite105 _ _ _ _ _ h ids cover

theorem entire105 (h : filed ds policy vs) :
    complete105 ds policy vs (reference ∘ vs) edge ↔
    ∀ ids : List I, audit a.journal rows vs edge ids = some true :=
  all_orders _ _ _ _ _ h
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
