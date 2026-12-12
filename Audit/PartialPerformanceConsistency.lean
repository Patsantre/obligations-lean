import Obligations.Consistency
import Obligations.PartialPerformance

namespace Obligations.Audit.PartialPerformanceConsistency
open Consistency PartialPerformance

structure History where
  enrichment : EnrichmentCase
  offer : Offer

inductive Conclusion where
  | mayRefuse | mustAccept

inductive Outcome where
  | outside311 | refusalAllowed | acceptanceRequired

/-- Гл. 1 § 2 и гл. 2 § 5. В деле одно предложение. Возможность
отказаться относится только к возражению о неполноте исполнения. -/
def partialOffer : Model History Unit Conclusion Unit Conclusion Outcome where
  admissible a := a.knownThrough.before a.cut = false
  possible a o :=
    let c := a.history.enrichment
    let p := a.history.offer
    match o with
    | .outside311 => ¬ (c.Applies311 ∧ p.IsPart)
    | .refusalAllowed => c.Applies311 ∧ p.IsPart ∧ ∀ src, ¬ c.permits src p
    | .acceptanceRequired => c.Applies311 ∧ p.IsPart ∧ ∃ src, c.permits src p
  derives a r _ conclusion := r = conclusion ∧ match r with
    | .mayRefuse => MayRefuseUnder311 a.history.enrichment a.history.offer
    | .mustAccept => MustAcceptUnder311 a.history.enrichment a.history.offer
  satisfies o _ f := match f with
    | .mayRefuse => o = .refusalAllowed
    | .mustAccept => o = .acceptanceRequired
  gap _ _ := False

theorem partialOffer_realizable : JointlyRealizable partialOffer := by
  intro a _
  let c := a.history.enrichment
  let p := a.history.offer
  by_cases active : c.Applies311 ∧ p.IsPart
  · by_cases permit : ∃ s, c.permits s p
    · refine ⟨.acceptanceRequired, ⟨active.1, active.2, permit⟩, ?_⟩
      intro rule _ conclusion h
      obtain ⟨rfl, h⟩ := h
      cases rule with
      | mustAccept => rfl
      | mayRefuse => exact (h.2.2 permit).elim
    · refine ⟨.refusalAllowed, ⟨active.1, active.2, fun s hs => permit ⟨s,hs⟩⟩, ?_⟩
      intro rule _ conclusion h
      obtain ⟨rfl, h⟩ := h
      cases rule with
      | mayRefuse => rfl
      | mustAccept => exact (permit h.2.2).elim
  · refine ⟨.outside311, active, ?_⟩
    intro rule _ conclusion h
    obtain ⟨rfl, h⟩ := h
    cases rule <;> exact (active ⟨h.1,h.2.1⟩).elim

theorem partialOffer_compatible : Compatible partialOffer :=
  joint_implies_compatible _ partialOffer_realizable
end Obligations.Audit.PartialPerformanceConsistency
