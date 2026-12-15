import Audit.BookOrderJournal
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
variable (j : Journal String P) (rows : List (Notice String))
variable (v : Input P) (key : Lot → K)

def observed (t : Parsed P) : Observation K := ⟨t.data.lots,v.deal.effective,key,t.n⟩

def confirms (f : K → Bool) :=
  ∃ (p : ConsecutivePayments String P) (s : Summary String P),
    payment j v.debt v.paid = some p ∧ calculate p rows v.cut v.day v.limit = some s ∧
    Events.saleAt j v.debt v.cut v.day = some (rowAt p v.day v.deal (f ∘ key) s)

theorem row_eq (p : ConsecutivePayments String P) (s : Summary String P) (f : K → Bool) :
    rowAt p v.day v.deal (f ∘ key) s =
      expected v p s (total (s.lots.filter (includeAt v.deal.effective (f ∘ key)))) := by
  simp only [rowAt,initial,portionAt,split_exact,expected]

theorem confirmed (f : K → Bool) :
    confirms j rows v key f ↔ ∃ t, parse j rows v = some t ∧ accepts (observed v key t) f := by
  constructor
  · rintro ⟨p,s,hp,hs,hx⟩
    rw [row_eq] at hx
    exact ⟨⟨p,s,_⟩,(parse_exact ..).mpr ⟨hp,hs,hx⟩,rfl⟩
  rintro ⟨t,h,a⟩
  obtain ⟨hp,hs,hx⟩ := (parse_exact ..).mp h
  refine ⟨t.p,t.data,hp,hs,?_⟩
  change total (t.data.lots.filter (includeAt v.deal.effective (f ∘ key))) = t.n at a
  rw [row_eq,a]
  exact hx

theorem read_back (f : K → Bool) (t : Parsed P) (ok : parse j rows v = some t) :
    confirms j rows v key f ↔ accepts (observed v key t) f := by
  rw [confirmed]
  constructor
  · rintro ⟨s,h,pass⟩
    cases Option.some.inj (h.symm.trans ok)
    exact pass
  exact fun pass => ⟨t,ok,pass⟩
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
