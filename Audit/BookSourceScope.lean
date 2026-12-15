import Audit.BookSourceRepair
namespace Obligations.Audit.BookAnswers
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
variable {I C E H K : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V) (b : Assessment H Unit) (r : Profile)

def extendible (z : Ledger refs p) :=
  ∃ y o, retain refs p z y ∧ realized refs p b r y ∧ links refs p b r y o

theorem any_start (ok : validAt refs p b r) (z : Ledger refs p) (hz : realized refs p b r z) :
    extendible refs p b r z ↔ ∃ o, common refs (data refs p) (assess b r) o := by
  constructor
  · rintro ⟨y,o,h⟩
    exact ⟨o,(repair refs p b r ok z hz o).mpr ⟨y,h⟩⟩
  rintro ⟨o,good⟩
  obtain ⟨y,h⟩ := (repair refs p b r ok z hz o).mp good
  exact ⟨y,o,h⟩

theorem local_start (ok : validAt refs p b r) : ∃ z, realized refs p b r z :=
  all_sources refs p b r fun i on => (ok i on).1

theorem works_exact (scope : Assessment H Unit → Prop) :
    works refs p scope r ↔ ∀ t, scope t → validAt refs p t r ∧
      (∃ z, realized refs p t r z) ∧
      ∀ z, realized refs p t r z → extendible refs p t r z := by
  constructor
  · rintro ⟨ok,all⟩ t h
    obtain ⟨out,w⟩ := all (assess t r) ⟨h,rfl⟩
    exact ⟨ok t h,local_start refs p t r (ok t h),fun z hz =>
      (any_start refs p t r (ok t h) z hz).mpr ⟨out.1,extract refs _ _ _ out w⟩⟩
  intro test
  refine ⟨fun t h => (test t h).1,?_⟩
  apply (RegistryIdentity.joint_iff refs (data refs p) _).mpr
  rintro ⟨history,cut,known,reading⟩ ⟨h,e⟩
  change reading = r at e
  subst reading
  obtain ⟨ok,⟨z,hz⟩,all⟩ := test ⟨history,cut,known,()⟩ h
  exact (any_start refs p _ r ok z hz).mp (all z hz)

theorem repair105 {J : Type} (addresses : Paragraph → J → Address C E)
    (plan : Plan (refsAt addresses) H K V) (scope : Assessment H Unit → Prop) :
    (∀ t, scope t → ∀ js ks, completeTest addresses plan sarbash t js ks) ↔
      ∀ t, scope t → validAt _ plan t sarbash ∧
        (∃ z, realized _ plan t sarbash z) ∧
        ∀ z, realized _ plan t sarbash z → extendible _ plan t sarbash z := by
  rw [← all_paragraphs,works_exact]

end Obligations.Audit.BookAnswers
