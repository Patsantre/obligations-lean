import Audit.BookReadingCaseTests
namespace Obligations.Audit.BookLedger
open BookFill Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology BookSuretyPayment
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {Id P X : Type} {V : X → Type} {t : Terms} {xs : Lawsuits Id P} {r : Profile}
  {need : Paragraph → Prop} {o : Full V}

theorem tailOne {k : Paragraph} {i : Item Id P V k} {s : Supply Id P V (exceptFor need k)}
    (h : allFit t xs r (add k i s) o) : allFit t xs r s o := by
  intro q m b
  simpa only [add,dif_neg m.2] using h q m.1 b

theorem tailGroup {K : Type} {root : K → Paragraph} {items : ∀ k, Item Id P V (root k)}
    {s : Supply Id P V (outside need root)}
    (h : allFit t xs r (insertGroup root items s) o) : allFit t xs r s o := by
  intro q m b
  simpa only [insertGroup,dif_neg m.2] using h q m.1 b

variable [DecidableEq P] (f : Finale P) {K : Type} [DecidableEq K] (grp : Block K)
  (last : LastGroup grp) (files : Lawsuits String P)
  (sheet : Full (grp.fields String P (FinalValue f)))

theorem readFinal (ok : allFit t files r (closeRows f grp last) sheet) :
    ∃ z, finalSolved f t r z ∧ ∀ i, sheet (finalColumn i) = finalReport f z i := by
  have each (i : FinalKey) : fits (finalItem f grp i) t files r sheet := by
    have h := ok (finalRoot i) (last.inside i) (final_root i)
    unfold closeRows at h
    rw [inserted finalRoot _ _ final_distinct] at h
    exact h
  let z : FinalAnswers P := fun i => (each i).choose
  refine ⟨z,fun i => (each i).choose_spec.1,?_⟩
  intro i
  have e : ParagraphFields.extendsReport sheet (finalLine f grp i (z i)) := (each i).choose_spec.2
  apply e
  simp [finalColumn,freeColumn,finalLine,finalReport]

end Obligations.Audit.BookLedger
