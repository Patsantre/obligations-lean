import Audit.ParagraphSources

namespace Obligations.Audit.PartialOfferSources
open Consistency PartialPerformance PartialPerformanceConsistency Paragraphs

private def active (h : History) := h.enrichment.Applies311 ∧ h.offer.IsPart
private def permitted (h : History) := ∃ src, h.enrichment.permits src h.offer

/-- Установленные факты могут быть представлены по-разному в двух
параграфах. Сопоставляются только признаки, определяющие вывод по ст. 311. -/
def agrees (h k : History) :=
  (active h ↔ active k) ∧ (active h → (permitted h ↔ permitted k))

private noncomputable def decision (h : History) : Outcome := by
  letI := Classical.propDecidable
  exact if active h then (if permitted h then .acceptanceRequired else .refusalAllowed) else .outside311

private theorem exact_result (a : Assessment History Unit) (valid : partialOffer.admissible a) (o : Outcome) :
    Composition.Witness partialOffer a o ↔ o = decision a.history := by
  have determines (x : Outcome) (w : Composition.Witness partialOffer a x) : x = decision a.history := by
    have pos := w.1
    cases x with
    | outside311 =>
      simp [decision,show ¬ active a.history from pos]
    | refusalAllowed =>
      obtain ⟨ap,part,no⟩ := pos
      have neg : ¬ permitted a.history := fun ⟨src,h⟩ => no src h
      simp [decision,show active a.history from ⟨ap,part⟩,neg]
    | acceptanceRequired =>
      obtain ⟨ap,part,yes⟩ := pos
      simp [decision,show active a.history from ⟨ap,part⟩,show permitted a.history from yes]
  constructor
  · exact determines o
  · intro eq
    have registered : Specializes partialOffer (entry ⟨.performance,4⟩).statement := .direct
    obtain ⟨x,w⟩ := registered.realizable (entry ⟨.performance,4⟩).proved a valid
    exact ((determines x w).trans eq.symm) ▸ w

/-- Совпадение источника в реестре ещё требует сверки предметных фактов. -/
theorem shared_iff (a b : Assessment History Unit) (va : partialOffer.admissible a)
    (vb : partialOffer.admissible b) :
    (∃ o, Composition.Witness partialOffer a o ∧ Composition.Witness partialOffer b o) ↔
      agrees a.history b.history := by
  simp only [exact_result a va,exact_result b vb,exists_eq_left']
  by_cases aa : active a.history <;> by_cases ab : active b.history <;>
    by_cases pa : permitted a.history <;> by_cases pb : permitted b.history <;>
    simp [decision,agrees,aa,ab,pa,pb]

theorem same_source : ParagraphSources.source ⟨.notion,1⟩ = ParagraphSources.source ⟨.performance,4⟩ := rfl

private def caseOf (allowed : Bool) (amount : Nat) : Assessment History Unit :=
  ⟨⟨⟨False,False,fun s _ => allowed = true ∧ s = .custom⟩,⟨100,amount⟩⟩,⟨0,0⟩,⟨0,0⟩,()⟩

example : ¬ ∃ o, Composition.Witness partialOffer (caseOf true 40) o ∧
    Composition.Witness partialOffer (caseOf false 40) o := by
  rw [shared_iff (caseOf true 40) (caseOf false 40) rfl rfl]
  intro eq
  have part : active (caseOf true 40).history := ⟨⟨id,id⟩,by decide,by decide⟩
  obtain ⟨_,wrong,_⟩ := (eq.2 part).mp ⟨.custom,rfl,rfl⟩
  contradiction

end Obligations.Audit.PartialOfferSources
