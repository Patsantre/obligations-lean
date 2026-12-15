import Audit.BookSourceScope
import Audit.BookPaymentExact
import Audit.BookBankGapBounds
import Audit.BookFineJoint
import Audit.BookFilingTests

namespace Obligations.Audit.BookAnswers
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings

section
open BookPayments
variable {J : Type} [DecidableEq J] (rs : J → Record) (ok : ready rs)
  (t : Assessment Unit Unit) (r : Profile)

theorem payments (z : Ledger (refs rs) (plan rs))
    (hz : realized (refs rs) (plan rs) t r z)
    (o : Outcome (J × Field) (fun k => BookPayments.Value k.2)) :
    links (refs rs) (plan rs) t r z o ↔ ∃ vs, answers rs vs ∧ o = shared rs vs := by
  have good : validAt (refs rs) (plan rs) t r := correct_inputs rs ok _
  rw [← BookPayments.exact rs ok (assess t r) (fun _ => True)]
  unfold registry
  rw [RegistryIdentity.exact,
    repair _ _ _ _ good z hz]
  constructor
  · intro fit
    exact ⟨z,fun _ _ => rfl,hz,fit⟩
  rintro ⟨y,keep,_,fit⟩ i on x member
  have f : fixed (number (refs rs) (index (refs rs) i)) = true := by
    obtain ⟨j,tag⟩ := i
    cases tag <;> rfl
  rw [← keep _ f] at member
  exact fit i on x member
end

section
open BookFiling
theorem filing (c : Case) (r : Profile) (z : Ledger (refs c) (plan c))
    (hz : realized (refs c) (plan c) (input c) r z) :
    extendible (refs c) (plan c) (input c) r z ↔ credited c ≤ c.upper + c.concurrent := by
  rw [any_start _ _ _ _ (BookFiling.valid c r) z hz,← BookFiling.works_exact c r]
  constructor
  · rintro ⟨o,w⟩
    refine ⟨fun _ h => h.symm ▸ BookFiling.valid c r,?_⟩
    apply (RegistryIdentity.joint_iff _ _ _).mpr
    rintro ⟨history,cut,known,reading⟩ ⟨e,eq⟩
    change reading = r at eq
    subst reading
    change Assessment.mk history cut known () = input c at e
    exact ⟨o,by rw [← e] at w; exact w⟩
  rintro ⟨_,works⟩
  obtain ⟨out,h⟩ := works (assess (input c) r) ⟨rfl,rfl⟩
  exact ⟨out.1,RegistryIdentity.extract _ _ _ _ out h⟩

theorem conflict :
    let c := sample 6
    (∃ z, realized (refs c) (plan c) (input c) sarbash z) ∧
    ∀ z, realized (refs c) (plan c) (input c) sarbash z →
      ¬extendible (refs c) (plan c) (input c) sarbash z :=
  ⟨local_start _ _ _ _ (BookFiling.valid _ sarbash),fun z hz e =>
    (show ¬credited (sample 6) ≤ (sample 6).upper + (sample 6).concurrent by decide)
      ((filing _ _ z hz).mp e)⟩
end

end Obligations.Audit.BookAnswers
