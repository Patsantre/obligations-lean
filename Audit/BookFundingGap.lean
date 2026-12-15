import Audit.BookFundingRows

namespace Obligations.Audit.BookReadings
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity
variable {I T A K P : Type} [DecidableEq I] [DecidableEq K] [DecidableEq P]
open ActFunding ActPaymentModel ActPayments
variable (resolve : A → I) (ws : List (Wire K P A))
  (b : Assessment (Files K P I T) Profile)

variable (i : I) (t : T) (out : Answers K I T)
  (w : Witness (fundedModel resolve ws T) b out)

theorem gap_iff_missing :
    (fundedModel resolve ws T).gap b (i,t) ↔ (out i).2 t = none := by
  let a := applyReading (review b)
  let x := result a i t out
  have act : ArchiveCalendar.AtDate (file a i t) (dates a i t) x := w.2 .award (i,t) _ rfl
  have row : validRow (file a i t) (dates a i t) x ((out i).2 t) := w.2 .posting (i,t) _ rfl
  let range := CourtArchiveRealization.courtRange (file a i t).hearing
  change range.admits none ↔ _
  have ok : range.admits x.choice := act.1
  cases h : (out i).2 t with
  | none =>
    rw [h] at row
    have e : x.choice = none := row.2.1
    rw [e] at ok
    exact ⟨fun _ => rfl,fun _ => ok⟩
  | some v =>
    rw [h] at row
    obtain ⟨n,_,_,e,_⟩ := row.2
    rw [e] at ok
    cases g : range <;> simp [g,CourtAwardRange.Awards.admits] at ok ⊢

theorem posted_iff (u : Terms) :
    (¬court.model.gap (courtInput b i t u) ()) ↔
      ∃ v, (out i).2 t = some v ∧ postingAt resolve ws b i t v := by
  rw [← court_gap resolve ws b i t u,gap_iff_missing resolve ws b i t out w]
  constructor
  · intro known
    cases e : (out i).2 t with
    | none => exact False.elim (known e)
    | some v => exact ⟨v,rfl,registered_posting resolve ws b i t out w v e⟩
  · rintro ⟨v,e,_⟩ h
    rw [e] at h
    contradiction

end Obligations.Audit.BookReadings
