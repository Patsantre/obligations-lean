import Audit.BookOrderUnitClose
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices

open Subsidiary (Portion)
open PortionPartitionConsistency
variable (xs : List (Offer P)) (d : Debt String) (t : Title P)

theorem untouched (paid : List Portion) (p : Portion) :
    live xs d t paid p = acquired xs d t p ↔
      ∀ u, p.lo ≤ u → u < p.hi → owner xs d u = some t → touched paid u = false := by
  let a := fun u => if unspent xs d t paid u then 1 else 0
  let b := fun u => if owner xs d u = some t then 1 else 0
  have pair (n : Nat) :
      unitSum a p.lo n ≤ unitSum b p.lo n ∧
      (unitSum a p.lo n = unitSum b p.lo n ↔
        ∀ u, p.lo ≤ u → u < p.lo+n → owner xs d u = some t → touched paid u = false) := by
    induction n with
    | zero => simp [unitSum]; omega
    | succ n ih =>
      rw [unitSum,unitSum]
      have one (u : Nat) : a u ≤ b u ∧
          (a u = b u ↔ (owner xs d u = some t → touched paid u = false)) := by
        by_cases h : owner xs d u = some t
        · by_cases e : touched paid u = false <;> simp [a,b,unspent,h,e]
        simp [a,b,unspent,h]
      obtain ⟨le,iff⟩ := one (p.lo+n)
      refine ⟨Nat.add_le_add ih.1 le,?_,?_⟩
      · intro same u l h
        by_cases e : u = p.lo+n
        · subst u; exact iff.mp (by omega)
        exact ih.2.mp (by omega) u l (by omega)
      intro all
      rw [ih.2.mpr (fun u l h => all u l (by omega)),iff.mpr (all _ (by omega) (by omega))]
  rw [live_exact,amount_exact,(pair _).2]
  exact ⟨fun h u a b => h u a (by omega),fun h u a b => h u a (by omega)⟩
end Slices
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
