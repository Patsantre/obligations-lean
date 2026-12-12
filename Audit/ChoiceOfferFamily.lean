import Audit.ChoiceCalendarSettlement

namespace Obligations.Audit.ChoiceOfferFamily
open ChoiceOfPerformance ChoiceTiming ChoiceSettlement ChoiceCalendarOrder PartialPerformance
open Consistency ChoiceConsistency PartialPerformanceConsistency Paragraphs

/-- The basis in unjust enrichment and the alternative agreement are
independently established in this class of cases. -/
structure File (Party Act : Type) where
  original : AlternativeDuty Party Act
  pay : Nat → Act
  offer : Offer
  enrichment : EnrichmentCase
  election : Election original.terms

variable {Party Act : Type}

private def choiceFacts (f : File Party Act) : Declaration (Content Act) :=
  ⟨f.original.terms,f.election.priorStage,f.election.initiative,f.election.selected⟩

private def offerFacts (f : File Party Act) : History := ⟨f.enrichment,f.offer⟩

inductive Section where | notionChoice | performanceChoice | notionOffer | performanceOffer

def reference : Section → Paragraph
  | .notionChoice => ⟨.notion,3⟩
  | .performanceChoice => ⟨.performance,15⟩
  | .notionOffer => ⟨.notion,1⟩
  | .performanceOffer => ⟨.performance,4⟩

structure Result (Party Act : Type) where
  fixed : Obligation Party Act
  offerStatus : PartialPerformanceConsistency.Outcome

def parts : Section → Family.Part (File Party Act) Unit (Result Party Act)
  | .notionChoice | .performanceChoice =>
    Family.part (alternative (Content Act)) ⟨choiceFacts,id⟩ (fun o => some o.fixed.content)
  | .notionOffer | .performanceOffer =>
    Family.part partialOffer ⟨offerFacts,id⟩ Result.offerStatus

theorem registered (s : Section) :
    Specializes (parts (Party := Party) (Act := Act) s).localModel (entry (reference s)).statement := by
  cases s <;> first | exact .direct | exact .typeArg (Content Act) .direct

def domain (a : Assessment (File Party Act) Unit) :=
  a.knownThrough.before a.cut = false ∧
  a.history.election.selected = .perform (a.history.pay a.history.offer.due)

def possible (a : Assessment (File Party Act) Unit) (r : Result Party Act) :=
  r.fixed = ⟨a.history.original.debtor,a.history.original.creditor,
    .perform (a.history.pay a.history.offer.due)⟩

theorem joint : JointlyRealizable (Family.model (parts (Party := Party) (Act := Act)) domain possible) := by
  intro a ha
  obtain ⟨clock,money⟩ := ha
  obtain ⟨status,accepted⟩ := partialOffer_realizable
    (Projection.apply ⟨offerFacts,id⟩ a) clock
  let r : Result Party Act := ⟨⟨a.history.original.debtor,a.history.original.creditor,
    .perform (a.history.pay a.history.offer.due)⟩,status⟩
  have choice := (declaration_exact a.history.original.terms a.history.election a.cut a.knownThrough
    (some (.perform (a.history.pay a.history.offer.due)))).mpr (congrArg some money.symm)
  refine ⟨r,(Family.witness_iff ..).mpr ⟨rfl,?_⟩⟩
  intro s _
  cases s <;> first | exact choice | exact accepted

/-- The basis of the obligation and the particular offer decide exactly
which of the three conclusions about incompleteness can occur. -/
theorem outcome_exact (a : Assessment (File Party Act) Unit) (valid : domain a) (r : Result Party Act) :
    Composition.Witness (Family.model parts domain possible) a r ↔
      possible a r ∧ match r.offerStatus with
        | .outside311 => ¬ (a.history.enrichment.Applies311 ∧ a.history.offer.IsPart)
        | .refusalAllowed => a.history.enrichment.Applies311 ∧ a.history.offer.IsPart ∧
            ∀ src, ¬ a.history.enrichment.permits src a.history.offer
        | .acceptanceRequired => a.history.enrichment.Applies311 ∧ a.history.offer.IsPart ∧
            ∃ src, a.history.enrichment.permits src a.history.offer := by
  constructor
  · intro w
    obtain ⟨fixed,localRows⟩ := (Family.witness_iff ..).mp w
    exact ⟨fixed,(localRows Section.notionOffer trivial).1⟩
  · rintro ⟨fixed,status⟩
    obtain ⟨ref,w⟩ := joint a valid
    obtain ⟨same,localRows⟩ := (Family.witness_iff ..).mp w
    have allowed := (localRows Section.notionOffer trivial).1
    change partialOffer.possible (Projection.apply ⟨offerFacts,id⟩ a) ref.offerStatus at allowed
    unfold partialOffer at allowed
    have eq : r.offerStatus = ref.offerStatus := by
      cases h : r.offerStatus <;> cases g : ref.offerStatus <;> simp only [h,g] at status allowed <;>
        first | rfl | exact False.elim (status ⟨allowed.1,allowed.2.1⟩) |
          exact False.elim (allowed ⟨status.1,status.2.1⟩) |
          obtain ⟨src,ok⟩ := status.2.2; exact False.elim (allowed.2.2 src ok) |
          obtain ⟨src,ok⟩ := allowed.2.2; exact False.elim (status.2.2 src ok)
    have df : r.fixed = ref.fixed := fixed.trans same.symm
    have identical : r = ref := by cases r; cases ref; cases df; cases eq; rfl
    exact identical.symm ▸ w

/-- The existence statement applies to every earliest election matching the
offer. A single reordering of the journal realizes the family's fixed duty. -/
theorem journal_joint (a : Assessment (File Party Act) Unit) (valid : domain a)
    [DecidablePred a.history.original.terms.available]
    (limit : Deadline a.history.original.terms.holder) (cal : PerformanceTerm.Calendar)
    (formed : Nat) (events : List (Event (Content Act)))
    (first : earliest a.history.original.terms limit cal formed a.cut.day events a.history.election) :
    ∃ r, Composition.Witness (Family.model parts domain possible) a r ∧
      ∃ left v right, events = left ++ v :: right ∧
        determinedAsOf a.history.original limit cal formed a.cut.day (v :: (left ++ right)) =
          some ⟨r.fixed,formed,a.history.election.day⟩ := by
  obtain ⟨r,all⟩ := joint a valid
  refine ⟨r,all,(ChoiceCalendarSettlement.determined_exact ..).mpr ⟨a.history.election,first,?_⟩⟩
  have fixed := ((Family.witness_iff ..).mp all).1
  unfold possible at fixed
  rw [fixed,valid.2]

end Obligations.Audit.ChoiceOfferFamily
