import Audit.BookOrderRivalCross
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices


structure Title (P : Type) where
  deal : String
  buyer : P
  time : Moment
  deriving DecidableEq

structure Offer (P : Type) where
  debt : Debt String
  lo : Nat
  hi : Nat
  title : Title P
  deriving DecidableEq

variable (xs : List (Offer P)) (d : Debt String) (u : Nat)

def active (x : Offer P) := x.debt = d ∧ x.lo ≤ u ∧ u < x.hi
instance (x : Offer P) : Decidable (active d u x) := by unfold active; infer_instance

def wins (t : Title P) :=
  (∃ x ∈ xs, active d u x ∧ x.title = t) ∧
  ∀ y ∈ xs, active d u y → t = y.title ∨ t.time.before y.title.time = true

theorem single {t s : Title P} (a : wins xs d u t) (b : wins xs d u s) : t = s := by
  obtain ⟨⟨x,hx,ax,rfl⟩,first⟩ := a
  obtain ⟨⟨y,hy,ay,rfl⟩,second⟩ := b
  rcases first y hy ay with e|lt
  · exact e
  rcases second x hx ax with e|gt
  · exact e.symm
  simp [Moment.before] at lt gt
  omega

def leads (x : Offer P) : Bool :=
  decide (active d u x) && xs.all fun y =>
    decide (active d u y → x.title = y.title ∨ x.title.time.before y.title.time = true)

def candidates := (xs.filter (leads xs d u)).map Offer.title

theorem candidate (t : Title P) : t ∈ candidates xs d u ↔ wins xs d u t := by
  simp only [candidates,List.mem_map,List.mem_filter,leads,Bool.and_eq_true,
    List.all_eq_true,decide_eq_true_eq,wins]
  constructor
  · rintro ⟨x,⟨m,a,f⟩,rfl⟩
    exact ⟨⟨x,m,a,rfl⟩,f⟩
  rintro ⟨⟨x,m,a,rfl⟩,f⟩
  exact ⟨x,⟨m,a,f⟩,rfl⟩

def owner := (candidates xs d u).head?

theorem owner_exact (t : Title P) : owner xs d u = some t ↔ wins xs d u t := by
  unfold owner
  cases h : candidates xs d u with
  | nil => rw [← candidate,h]; simp
  | cons x rest =>
    have w := (candidate xs d u x).mp (h.symm ▸ List.Mem.head _)
    exact ⟨fun e => Option.some.inj e ▸ w,fun v => congrArg some (single _ _ _ w v)⟩
end Slices
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
