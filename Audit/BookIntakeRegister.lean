import Audit.BookIntakeWorld
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


namespace Desk
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] {r : Profile}

open Versions.Catalog
structure Register where
  court : Stamp PenaltyConsistency.CourtHistory Penalty.MinimumUnitReading → Option (Option Nat)
  bank : Stamp GuaranteeLossConsistency.History Unit → Option Int

def recordedBy (k : Register) (x : Catalog.Row) :=
  (∀ a, x.award = some a → k.court x.hearing = some a) ∧
  (∀ a, x.amount = some a → k.bank x.loss = some a)

theorem together {k : Register} {x y : Catalog.Row} (a : recordedBy k x) (b : recordedBy k y) :
    compatibleRows x y := by
  constructor
  · intro e u v p q
    have hu := a.1 u p
    rw [e,b.1 v q] at hu
    exact (Option.some.inj hu).symm
  intro e u v p q
  have hu := a.2 u p
  rw [e,b.2 v q] at hu
  exact (Option.some.inj hu).symm

variable {D : Type _}
theorem registry {K V : Type} (key : D → K) (value : D → Option V)
    (ok : ∀ i j, key i = key j → sameWhenKnown (value i) (value j)) :
    ∃ f : K → Option V, ∀ k v, f k = some v ↔ ∃ i, key i = k ∧ value i = some v := by
  let hit := fun k v => ∃ i, key i = k ∧ value i = some v
  letI : ∀ k, Decidable (∃ v, hit k v) := fun _ => Classical.propDecidable _
  refine ⟨fun k => if h : ∃ v, hit k v then some h.choose else none,?_⟩
  intro k v
  simp only
  split
  · rename_i h
    constructor
    · intro e
      exact (Option.some.inj e) ▸ h.choose_spec
    rintro ⟨i,p,q⟩
    obtain ⟨j,s,t⟩ := h.choose_spec
    exact congrArg some (ok j i (s.trans p.symm) _ _ t q)
  rename_i h
  exact ⟨fun e => e.elim,fun w => (h ⟨v,w⟩).elim⟩

end Desk
end Obligations.Audit.BookFill.Intake
