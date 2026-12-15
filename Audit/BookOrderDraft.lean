import Audit.BookOrderCompact
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]

structure Draft (a : Archive P) (rows : List (Notice String)) where
  trial : Trial a sarbash
  data : Summary String P
  deal : Resale String P
  facts : DealFacts String P
  gross : Nat
  trace : ∀ x h, let d := (trial.compile x h).book
    let part := allocate (Summary.pool d.p data) gross
    calculate d.p rows d.cut d.day trial.q.interest.cut.day = some data ∧
    d.out = receive data.base data.first.sold.day part ∧
    ResaleOK d.p part deal data.first.sold.day d.cut ∧
    sameDocument d.p part deal d.cut facts ∧
    query d [] resaleRoot = ⟨resaleRoot,transferArgs String P,assigned d.p part deal⟩

variable {a : Archive P} {rows : List (Notice String)}
variable (v : Draft a rows) (key : Lot → K)
def observe : Observation K := ⟨v.data.lots,v.deal.effective,key,v.gross⟩

theorem portion (p : ConsecutivePayments String P) (f : K → Bool)
    (ok : accepts (observe v key) f) :
    initial p v.deal (f ∘ key) v.data = allocate (Summary.pool p v.data) v.gross := by
  unfold initial portionAt
  rw [split_exact]
  exact congrArg (allocate _) ok

def assemble (f : K → Bool) (ok : accepts (observe v key) f) : Issue a rows sarbash := by
  refine ⟨v.trial,v.data,v.deal,v.facts,f ∘ key,?_⟩
  intro x h
  let d := (v.trial.compile x h).book
  obtain ⟨read,out,rest⟩ := v.trace x h
  have eq := portion v key d.p f ok
  have grouped : d.out = groupedAt d.p v.deal (f ∘ key) v.data := by
    unfold groupedAt
    rw [eq]
    exact out
  refine ⟨(compute_exact ..).mpr ⟨read,?_⟩,grouped,?_⟩
  · rw [← grouped]
    exact d.now
  rw [eq]
  exact rest
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
