import Audit.BookLedgerFront
namespace Obligations.Audit.BookLedger
open BookFill Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology BookSuretyPayment
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {Id P X : Type} {V : X → Type} {t : Terms} {xs : Lawsuits Id P} {r : Profile}
  {need : Paragraph → Prop}

theorem readyOne {k : Paragraph} {i : Item Id P V k} {s : Supply Id P V (exceptFor need k)}
    (h : allReady t xs r (add k i s)) : allReady t xs r s := by
  intro q m b
  simpa only [add,dif_neg m.2] using h q m.1 b

theorem readyGroup {K : Type} {root : K → Paragraph} {items : ∀ k, Item Id P V (root k)}
    {s : Supply Id P V (outside need root)}
    (h : allReady t xs r (insertGroup root items s)) : allReady t xs r s := by
  intro q m b
  simpa only [insertGroup,dif_neg m.2] using h q m.1 b

theorem validPart {K : Type} [DecidableEq K] (b : Block K) (d : b.Source)
    {s : Supply Id P (b.fields Id P V) b.remaining}
    (h : allReady t xs r (b.add d s)) : b.valid t r d := by
  intro k
  have g := h (b.root k) (b.need k) (b.primary k)
  unfold Block.add at g
  rw [inserted _ _ _ b.distinct] at g
  exact g.1

theorem offer_same {x y : PartialPerformanceConsistency.Outcome} {a}
    (v : PartialPerformanceConsistency.partialOffer.admissible a)
    (l : Witness PartialPerformanceConsistency.partialOffer a x)
    (w : Witness PartialPerformanceConsistency.partialOffer a y) : x = y :=
  Determined.covered_exact ⟨.notion,1⟩ (List.mem_filter.mpr ⟨ParagraphReview.covers _,rfl⟩)
    PUnit.unit a v x y l w

end Obligations.Audit.BookLedger
