import Audit.ChoiceCalendarOrder

namespace Obligations.Audit.ChoiceCalendarSettlement
open ChoiceTiming ChoiceSettlement ChoiceCalendarOrder Consistency ChoiceConsistency PartialPerformance Money

variable (d : AlternativeDuty Party Act) [DecidablePred d.terms.available]
variable (limit : Deadline d.terms.holder) (cal : PerformanceTerm.Calendar) (formed cut : Nat)
variable (events : List (Event (Content Act)))

/-- Every attainable fixed duty retains the original parties, the original
formation date, and the actual day of the effective election. -/
theorem determined_exact (out : Determined Party Act) :
    (∃ left v right, events = left ++ v :: right ∧
      determinedAsOf d limit cal formed cut (v :: (left ++ right)) = some out) ↔
    ∃ e, earliest d.terms limit cal formed cut events e ∧
      out = ⟨⟨d.debtor,d.creditor,e.selected⟩,formed,e.day⟩ := by
  constructor
  · rintro ⟨left,v,right,split,result⟩
    cases h : electionAsOf d.terms limit cal formed cut (v :: (left ++ right)) with
    | none => simp [determinedAsOf,h] at result
    | some e =>
      refine ⟨e,(earliest_iff_replay ..).mpr ⟨left,v,right,split,h⟩,?_⟩
      simpa [determinedAsOf,h,AlternativeDuty.fixedDuty] using result.symm
  · rintro ⟨e,he,rfl⟩
    obtain ⟨left,v,right,split,h⟩ := (earliest_iff_replay ..).mp he
    exact ⟨left,v,right,split,by simp [determinedAsOf,h,AlternativeDuty.fixedDuty]⟩

/-- The later judicial reading about missing instructions refers to exactly
the same absence of an effective event as the undetermined duty. -/
theorem missing_directions_exact (onlyObstacle : Bool) :
    protectedForMissingDirections d.terms limit cal formed cut events onlyObstacle = true ↔
      onlyObstacle = true ∧ formed ≤ cut ∧ d.terms.holder ≠ .debtor ∧
      determinedAsOf d limit cal formed cut events = none ∧
      ∀ e, ¬ recorded d.terms limit cal formed cut events e := by
  rw [← no_election_iff]
  cases h : electionAsOf d.terms limit cal formed cut events <;>
    simp [protectedForMissingDirections,determinedAsOf,h,and_assoc]

/-- A money obligation selected before a distinct partial payment. Both
accounting states and the declaration refer to the same calendar election. -/
theorem partial_payment (pay : Nat → Act) (offer : Offer)
    (rule : Rule311) (applies : rule.applies) (part : offer.IsPart)
    (allowed : ∃ src, rule.permits src offer)
    (e : Election d.terms) (first : earliest d.terms limit cal formed cut events e)
    (money : e.selected = .perform (pay offer.due)) (known : Surety.Moment)
    (clock : known.before ⟨e.day,0⟩ = false) :
    let duty : Obligation Party Act := ⟨d.debtor,d.creditor,.perform (pay offer.due)⟩
    (∃ left v right, events = left ++ v :: right ∧
      electionAsOf d.terms limit cal formed cut (v :: (left ++ right)) = some e ∧
      determinedAsOf d limit cal formed cut (v :: (left ++ right)) = some ⟨duty,formed,e.day⟩) ∧
    (alternative (Content Act)).admissible
      (ElectionDeclaration.assessment d.terms e.priorStage e.initiative e.selected ⟨e.day,0⟩ known) ∧
    Composition.Witness (alternative (Content Act))
      (ElectionDeclaration.assessment d.terms e.priorStage e.initiative e.selected ⟨e.day,0⟩ known)
      (some (.perform (pay offer.due))) ∧ rule.MustAccept offer ∧
    remainingClaim duty pay offer rfl .proposed = some duty ∧
    remainingClaim duty pay offer rfl (.credited (Nat.le_of_lt part.2)) =
      some ⟨d.debtor,d.creditor,.perform (pay (offer.due - offer.offered))⟩ := by
  obtain ⟨left,v,right,split,h⟩ := (earliest_iff_replay ..).mp first
  have fixes := e.authorized
  rw [money] at fixes
  exact ⟨⟨left,v,right,split,h,by simp [determinedAsOf,h,AlternativeDuty.fixedDuty,money]⟩,
    clock,(declaration_exact ..).mpr (congrArg some money.symm),
    fromChoiceToBalance d pay offer fixes rule applies part allowed⟩

end Obligations.Audit.ChoiceCalendarSettlement
