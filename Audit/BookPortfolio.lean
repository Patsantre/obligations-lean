import Audit.BookBatchScope
namespace Obligations.Audit.BookFill
open Consistency Composition BookReadings BookChronology BookSuretyPayment
variable {H I : Type} {r : Profile}

structure SectionPlan (H : Type) (r : Profile) where
  Rule : Type
  Claim : Type
  Result : Type
  model : Model H Profile Rule Claim (Result → Prop) Result
  view : H → Assessment H Profile
  reading : ∀ h, (view h).reading = r
  valid : ∀ h, model.admissible (view h)
  ledger : Result → Ledger
  low : H → Key → Nat
  high : H → Key → Nat
  projection : ∀ h t,
    (∃ o, Witness model (view h) o ∧ ledger o = t) ↔
      ∀ k, ∃ n, t k = some n ∧ low h k ≤ n ∧ n ≤ high h k

namespace Portfolio
variable (p : I → SectionPlan H r)
abbrev Answers := (i : I) → (p i).Result
abbrev Address (I : Type) := I × Key
abbrev Links (I : Type) := Address I → Address I → Prop
def field (y : Answers p) (x : Address I) := (p x.1).ledger (y x.1) x.2
def lower (h : I → H) (x : Address I) := (p x.1).low (h x.1) x.2
def upper (h : I → H) (x : Address I) := (p x.1).high (h x.1) x.2
variable (links : Links I)

def consistent (h : I → H) := overlaps links (lower p h) (upper p h)

def agree (y : Answers p) := ∀ x z, links x z → field p y x = field p y z

theorem simultaneous (h : I → H) :
    (∃ y : Answers p, agree p links y ∧
      ∀ i, Witness (p i).model ((p i).view (h i)) (y i)) ↔ consistent p links h := by
  unfold consistent
  rw [← intervals_exact]
  constructor
  · rintro ⟨y,same,w⟩
    have entry (x : Address I) :=
      ((p x.1).projection (h x.1) _).mp ⟨y x.1,w x.1,rfl⟩ x.2
    let n := fun x => Classical.choose (entry x)
    have value (x) : field p y x = some (n x) := (Classical.choose_spec (entry x)).1
    refine ⟨n,fun x => (Classical.choose_spec (entry x)).2,?_⟩
    intro x z edge
    apply Option.some.inj
    rw [← value x,← value z,same x z edge]
  rintro ⟨n,bounds,same⟩
  have one (i) := ((p i).projection (h i) (fun k => some (n (i,k)))).mpr
    (fun k => ⟨_,rfl,bounds (i,k)⟩)
  let y := fun i => Classical.choose (one i)
  have value (x : Address I) : field p y x = some (n x) :=
    congrFun (Classical.choose_spec (one x.1)).2 x.2
  refine ⟨y,?_,fun i => (Classical.choose_spec (one i)).1⟩
  intro x z edge
  rw [value,value,same x z edge]

end Portfolio
end Obligations.Audit.BookFill
