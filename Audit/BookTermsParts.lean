import Audit.PartialOfferSources
namespace Obligations.Audit.BookTerms
open Consistency Composition

open PartialPerformance PartialPerformanceConsistency

inductive Division where
  | impossible | together | divisible
  deriving DecidableEq

def division (physical simultaneous : Bool) : Division :=
  if !physical then .impossible else if simultaneous then .together else .divisible

def assessed (d : Division) (r : Rule311) : Rule311 :=
  {r with applies := d = .divisible ∧ r.applies}

variable (d : Division) (r : Rule311) (o : Offer)

theorem part_exact :
    ((assessed d r).MustAccept o ↔ d = .divisible ∧ r.MustAccept o) ∧
    ((assessed d r).MayRefuse o ↔ d = .divisible ∧ r.MayRefuse o) := by
  simp [assessed,Rule311.MustAccept,Rule311.MayRefuse,and_assoc]

theorem exclusive :
    ¬ ((assessed d r).MayRefuse o ∧ (assessed d r).MustAccept o) :=
  fun h => h.1.2.2 h.2.2.2

theorem exhaustive :
    ((assessed d r).MayRefuse o ∨ (assessed d r).MustAccept o) ↔
      d = .divisible ∧ r.applies ∧ o.IsPart := by
  rw [(part_exact ..).1,(part_exact ..).2]
  by_cases h : ∃ s, r.permits s o <;> simp [Rule311.MayRefuse,Rule311.MustAccept,h]

/- Технический адаптер к полю исключения, без вывода об основании по гл. 60. -/
variable (a : Assessment History Unit)
def restricted : Assessment History Unit :=
  {a with history := {a.history with enrichment := {a.history.enrichment with
    specialRuleDisplaces := d ≠ .divisible ∨ a.history.enrichment.specialRuleDisplaces}}}

theorem scoped_rule :
    (restricted d a).history.enrichment.Applies311 ↔
      d = .divisible ∧ a.history.enrichment.Applies311 := by
  simp [restricted,EnrichmentCase.Applies311,and_assoc]

theorem joint_part (va : partialOffer.admissible a) :
    (∃ o, Witness partialOffer a o ∧ Witness partialOffer (restricted d a) o) ↔
      d = .divisible ∨ ¬ (a.history.enrichment.Applies311 ∧ a.history.offer.IsPart) := by
  rw [PartialOfferSources.shared_iff _ _ va (show partialOffer.admissible (restricted d a) from va)]
  constructor
  · intro h
    by_cases act : a.history.enrichment.Applies311 ∧ a.history.offer.IsPart
    · exact .inl ((scoped_rule d a).mp (h.1.mp act).1).1
    exact .inr act
  intro h
  refine ⟨⟨fun act => ?_,fun act => ⟨((scoped_rule d a).mp act.1).2,act.2⟩⟩,fun _ => Iff.rfl⟩
  exact ⟨(scoped_rule d a).mpr ⟨h.resolve_right (fun k => k act),act.1⟩,act.2⟩

theorem picture_and_price (part : o.IsPart) (applies : r.applies)
    (allowed : r.permits .terms o) :
    ¬ (assessed (division false false) r).MustAccept o ∧
    (assessed (division true false) r).MustAccept o ∧
    ¬ (assessed (division true true) r).MustAccept o :=
  by
    refine ⟨?_,⟨⟨rfl,applies⟩,part,.terms,allowed⟩,?_⟩ <;> intro h <;> cases h.1.1

/-- Отдельная оценка добровольного принятия при сохранении интереса кредитора. -/
def advisable (unaffected : Bool) :=
  (assessed d r).MayRefuse o ∧ unaffected = true

theorem voluntary (h : advisable d r o true) :
    (assessed d r).MayRefuse o ∧ ¬ (assessed d r).MustAccept o :=
  ⟨h.1,fun k => exclusive d r o ⟨h.1,k⟩⟩

theorem kit (part : o.IsPart) (applies : r.applies) (permission : r.permits .terms o) :
    ¬ ((assessed (division true true) r).MayRefuse o ∨
       (assessed (division true true) r).MustAccept o) ∧
    (assessed (division true false) r).MustAccept o := by
  rw [exhaustive]
  exact ⟨(fun h => nomatch h.1),⟨rfl,applies⟩,part,.terms,permission⟩

end Obligations.Audit.BookTerms
