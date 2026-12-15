import Audit.BookOrderUnitInput
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices

open Subsidiary (Portion)
open PortionPartitionConsistency
variable (xs : List (Offer P)) (d : Debt String) (t : Title P)

def regions (filter : Title P → Bool) :=
  (xs.filter fun x => decide (x.debt = d) && filter x.title).map
    fun x => Portion.mk x.lo x.hi

def hit (filter : Title P → Bool) (u : Nat) :=
  (regions xs d filter).any (·.has u)

theorem hit_exact (filter : Title P → Bool) (u : Nat) :
    hit xs d filter u = true ↔ ∃ x ∈ xs, active d u x ∧ filter x.title = true := by
  simp only [hit,regions,List.any_eq_true,List.mem_map,List.mem_filter,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨x,⟨m,debt,ok⟩,rfl⟩,h⟩
    simp [Portion.has] at h
    exact ⟨x,m,⟨debt,h⟩,ok⟩
  rintro ⟨x,m,⟨debt,h⟩,ok⟩
  exact ⟨_,⟨x,⟨m,debt,ok⟩,rfl⟩,by simpa [Portion.has] using h⟩

def through (y : Title P) := !t.time.before y.time
def blocker (y : Title P) := through t y && decide (t ≠ y)

theorem measure_point (u : Nat) :
    owner xs d u = some t ↔ hit xs d (through t) u = true ∧ hit xs d (blocker t) u ≠ true := by
  simp only [owner_exact,Ne,hit_exact]
  constructor
  · rintro ⟨⟨x,m,a,rfl⟩,first⟩
    refine ⟨⟨x,m,a,by simp [through,Moment.before]⟩,?_⟩
    rintro ⟨y,n,b,l⟩
    rcases first y n b with e|e <;> simp [blocker,through,e] at l
  rintro ⟨⟨x,m,a,h⟩,clear⟩
  refine ⟨⟨x,m,a,?_⟩,?_⟩
  · by_cases eq : t = x.title
    · exact eq.symm
    exact False.elim (clear ⟨x,m,a,by simp [blocker,h,eq]⟩)
  intro y n b
  by_cases eq : t = y.title
  · exact .inl eq
  cases e : t.time.before y.title.time with
  | true => exact .inr rfl
  | false => exact False.elim (clear ⟨y,n,b,by simp [blocker,through,eq,e]⟩)
end Slices
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
