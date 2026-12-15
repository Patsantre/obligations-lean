import Audit.BookOrderDraft
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
variable {a : Archive P} {rows : List (Notice String)}

def forget (z : Issue a rows sarbash) : Draft a rows := by
  refine ⟨z.trial,z.data,z.deal,z.facts,
    total (z.data.lots.filter (includeAt z.deal.effective z.order)),?_⟩
  intro x h
  obtain ⟨read,out,rest⟩ := z.trace x h
  unfold groupedAt initial portionAt at out
  simp only [initial,portionAt,split_exact] at rest
  rw [split_exact] at out
  exact ⟨((compute_exact ..).mp read).1,out,rest⟩

theorem existing (z : Issue a rows sarbash) :
    accepts (observe (forget z) id) z.order := rfl

variable (ds : I → Draft a rows) (key : I → Lot → K) (policy : Policy P)
def observations (i : I) := observe (ds i) (key i)
def explains (f : K → Bool) := ∀ i, accepts (observations ds key i) f
def chosen (f : K → Bool) (ok : explains ds key f) (i : I) :=
  assemble (ds i) (key i) f (ok i)

def certifiedAll :=
  ∃ (f : K → Bool) (ok : explains ds key f),
    ∀ policy, joint (certified (chosen ds key f ok) policy)
      (ties (applyPolicy (submissions (chosen ds key f ok)) policy))

theorem realization :
    certifiedAll ds key ↔ ∃ f, explains ds key f := by
  constructor
  · exact fun ⟨f,ok,_⟩ => ⟨f,ok⟩
  exact fun ⟨f,ok⟩ => ⟨f,ok,fun policy => certified105 _ policy⟩

variable [DecidableEq K]
theorem finite105 (ids : List I) (cover : ∀ i, i ∈ ids) :
    passes (observations ds key) ids = true ↔ certifiedAll ds key :=
  (finite_orders _ ids cover).trans (realization ..).symm

theorem unrestricted105 :
    certifiedAll ds key ↔ ∀ ids : List I, passes (observations ds key) ids = true :=
  (realization ..).trans (compact_orders _ )
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
