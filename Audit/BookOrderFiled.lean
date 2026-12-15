import Audit.BookOrderLinked
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (key : I → Lot → K) (policy : Policy P)
variable (vs : I → Input P)

def filed := ∀ i, let d := (applyPolicy (fun i => (ds i).trial) policy i).book
  (vs i).debt = debtOf d.p ∧ (vs i).paid = d.p.suretyPayment.day ∧
  (vs i).cut = d.cut ∧ (vs i).day = d.day ∧ (vs i).limit = (ds i).trial.q.interest.cut.day ∧
  (vs i).deal = (ds i).deal ∧
  Events.saleAt a.journal (debtOf d.p) d.cut d.day =
    some (expected (vs i) d.p (ds i).data (ds i).gross)

theorem read_filed (h : filed ds policy vs) (i : I) :
    parse a.journal rows (vs i) =
      some ⟨(applyPolicy (fun i => (ds i).trial) policy i).book.p,(ds i).data,(ds i).gross⟩ := by
  let t := (ds i).trial
  let choice := (selection _ t.valid (policy (courtId t.q))).1
  obtain ⟨debt,paid,cut,day,limit,_,sale⟩ := h i
  apply (parse_exact ..).mpr
  refine ⟨?_,?_,?_⟩
  · rw [debt,paid]
    exact (t.origin _ choice).payment.1
  · rw [cut,day,limit]
    exact ((ds i).trace _ choice).1
  rw [debt,cut,day]
  exact sale

theorem filed_linked (h : filed ds policy vs) : linked ds vs :=
  fun i => ⟨_,read_filed ds policy vs h i,(h i).2.2.2.2.2.1⟩

def entry (j : Journal String P) (rows : List (Notice String)) (vs : I → Input P) (i : I) := (parse j rows (vs i)).map fun t =>
  summary t.p t.data (vs i).deal t.n

theorem entry_eq (h : filed ds policy vs) (i : I) :
    entry a.journal rows vs i = some (proposed ds policy i) := by
  rw [entry,read_filed ds policy vs h i,(h i).2.2.2.2.2.1]
  rfl
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
