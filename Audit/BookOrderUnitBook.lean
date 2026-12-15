import Audit.BookOrderAward
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices


variable (xs pins : List (Offer P)) (face : Debt String → Nat)
def terms := xs.map fun x => ((x.debt,x.title.deal),x.title)
def possible :=
  Rival.Table.coherent (terms xs) ∧
  (∀ x ∈ xs, x.lo < x.hi ∧ x.hi ≤ face x.debt) ∧
  ∃ f : Register P, accurate xs f ∧ (∀ x ∈ xs, totalOn f x) ∧
    ∀ x ∈ pins, x ∈ xs ∧ honors f x

def verify :=
  Rival.Table.test (terms xs) &&
    xs.all (fun x => decide (x.lo < x.hi ∧ x.hi ≤ face x.debt) && checkAt xs x none) &&
    pins.all (fun x => decide (x ∈ xs) && checkAt xs x (some x.title))

theorem exact_book : verify xs pins face = true ↔ possible xs pins face := by
  simp only [verify,Bool.and_eq_true,Rival.Table.exact_test,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨table,all⟩,fixed⟩
    refine ⟨table,fun x m => (all x m).1,owner xs,owner_exact xs,?_,?_⟩
    · exact fun x m => (total_iff xs x m).mp (all x m).2
    exact fun x m => ⟨(fixed x m).1,(honors_iff xs x (fixed x m).1).mp (fixed x m).2⟩
  rintro ⟨table,valid,f,ok,all,fixed⟩
  have eq := canonical xs f ok
  subst f
  exact ⟨⟨table,fun x m => ⟨valid x m,(total_iff xs x m).mpr (all x m)⟩⟩,
    fun x m => ⟨(fixed x m).1,(honors_iff xs x (fixed x m).1).mpr (fixed x m).2⟩⟩

theorem no_double (ok : possible xs pins face) (x y : Offer P)
    (a : x ∈ pins) (b : y ∈ pins) (d : x.debt = y.debt)
    (overlap : max x.lo y.lo < min x.hi y.hi) : x.title = y.title := by
  obtain ⟨_,_,f,_,_,honor⟩ := ok
  have one := (honor x a).2 (max x.lo y.lo) ⟨rfl,by omega,by omega⟩
  have two := (honor y b).2 (max x.lo y.lo) ⟨rfl,by omega,by omega⟩
  rw [d] at one
  exact Option.some.inj (one.symm.trans two)
end Slices
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
