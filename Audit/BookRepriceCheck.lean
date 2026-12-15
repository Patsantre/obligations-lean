import Audit.BookRepriceScope
namespace Obligations.Audit.BookReprice
open BookLife (History)
open BookDiagnosis.Positive (Variant termsOf offsetOK bankOK accept)
open PersonalLiquidationConsistency (Sequence)
open BookAfterCut (Policy below coherent)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev Request := Version × History × Nat
def asks (qs : List Request) : Demand := fun i xs n => (i,xs,n) ∈ qs
def sig (q : Request) := signature q.1 q.2.1
def confirmed (q : Request) := BookLife.cap (BookLife.result (details q.1) q.2.1) == some q.2.2

variable (part objected intact yes : Bool) (seq : Sequence)
variable (m : Variant) (x : Option Nat) (gap : Option Int) (r : Policy) (qs : List Request)

def checkBase := (offsetOK m x && bankOK gap) && qs.all confirmed
def checkStrict := checkBase m x gap qs && qs.all fun a =>
  decide (BookEffective.legal (sig a) a.2.2) &&
    qs.all fun b => decide (below r (sig a) (sig b) → a.2.2 ≤ b.2.2)
def checkStaged := checkBase m x gap qs && qs.all fun a =>
  decide (a.2.2 ≤ BookAfterCut.hi (sig a))

theorem base_ok : checkBase m x gap qs = true ↔
    BookGround.audit105 (termsOf m) part objected intact yes seq x gap ∧ correct (asks qs) := by
  rw [checkBase,Bool.and_eq_true,accept part objected intact yes seq,List.all_eq_true]
  exact and_congr Iff.rfl ⟨fun h i xs n mem => (beq_iff_eq ..).mp (h (i,xs,n) mem),
    fun h a mem => (beq_iff_eq ..).mpr (h _ _ _ mem)⟩

theorem strict_exact : checkStrict m x gap r qs = true ↔
    strict (termsOf m) part objected intact yes seq x gap r (asks qs) := by
  rw [strict105,checkStrict,Bool.and_eq_true,base_ok part objected intact yes seq,and_assoc]
  simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_iff]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  constructor
  · intro ok
    constructor
    · rintro _ n ⟨i,xs,h,rfl⟩
      exact (ok (i,xs,n) h).1
    rintro _ n _ k ⟨i,xs,h,rfl⟩ ⟨j,ys,l,rfl⟩
    exact (ok (i,xs,n) h).2 (j,ys,k) l
  rintro h ⟨i,xs,n⟩ mem
  refine ⟨h.1 _ n ⟨i,xs,mem,rfl⟩,?_⟩
  rintro ⟨j,ys,k⟩ ok
  exact h.2 _ n _ k ⟨i,xs,mem,rfl⟩ ⟨j,ys,ok,rfl⟩

theorem staged_exact : checkStaged m x gap qs = true ↔
    staged (termsOf m) part objected intact yes seq x gap r (asks qs) := by
  rw [staged105,checkStaged,Bool.and_eq_true,base_ok part objected intact yes seq,and_assoc]
  simp only [List.all_eq_true,decide_eq_true_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h i xs n mem => h (i,xs,n) mem,fun h a mem => h _ _ _ mem⟩)

end Obligations.Audit.BookReprice
