import Audit.BookEarlySaleInterest
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests BookSanctionTests Damages DefaultInterest
open Consistency Composition BookSanctions
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def accepted (e : Edit) (a : Accrued) (x : Result) :=
  BookSanctions.valid (bill e a) ∧ Witness (model (bill e a)) (atDate (bill e a)) x

theorem fixed (e : Edit) (a : Accrued) (ok : verified e a) (n : Option Nat) :
    allowed (bill e a) n ↔ n = some 16 :=
  filed _ ((BookEarlySale.valid e a).mpr ok) (doc := doc 16) rfl rfl n

theorem unique (e : Edit) {a b : Accrued} {x y : Result}
    (hx : accepted e a x) (hy : accepted e b y) : a = b ∧ x = y := by
  have ha := (BookEarlySale.valid e a).mp hx.1
  have hb := (BookEarlySale.valid e b).mp hy.1
  have eq := Except.ok.inj (ha.1.symm.trans hb.1)
  subst b
  exact ⟨rfl,BookSanctions.unique _ hx.2 hy.2
    (((fixed e a ha _).mp hx.2.1).trans ((fixed e a ha _).mp hy.2.1).symm)⟩

theorem exists_iff (e : Edit) (a : Accrued) :
    (∃ x, accepted e a x) ↔ verified e a := by
  constructor
  · rintro ⟨_,h,_⟩
    exact (BookEarlySale.valid e a).mp h
  intro h
  have ok := (BookEarlySale.valid e a).mpr h
  obtain ⟨x,hx,_⟩ := (extend _ ok (some 16)).mpr ((fixed e a h _).mpr rfl)
  exact ⟨x,ok,hx⟩

theorem failure (e : Edit) {err} (h : assess e = .error err) :
    ¬ ∃ a x, accepted e a x := by
  rintro ⟨a,x,hx⟩
  have wrong := ((exists_iff e a).mp ⟨x,hx⟩).1
  rw [h] at wrong
  contradiction

theorem combined (e : Edit) (a : Accrued) (x : Result) (h : accepted e a x) :
    x.choice = some 16 ∧ x.combined = some (BookSanctions.settled (bill e a) 16) ∧
    (BookSanctions.settled (bill e a) 16).total = max (a.amount+16) 20 := by
  have eq := (fixed e a ((BookEarlySale.valid e a).mp h.1) _).mp h.2.1
  have line := ((BookSanctions.witness_iff ..).mp h.2).2 .combined
  simp only [law,eq] at line
  refine ⟨eq,line.1,?_⟩
  rw [BookSanctions.total]
  rfl

end Obligations.Audit.BookEarlySale
