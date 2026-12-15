import Audit.BookSparseJoin
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

variable (rows : I → Entry K V) (keep : Question → Prop) (base : Question → Reply)
local notation "Q" => fun i => Entry.ask (rows i)

def unified := solves rows keep base (fun _ => True)

theorem compact (ok : sound base) :
    unified rows keep base ↔ ∀ ids : List I, solves rows keep base (fun i => i ∈ ids) := by
  constructor
  · rintro ⟨g,o,h,e,all⟩ ids
    exact ⟨g,o,h,e,fun i _ => all i trivial⟩
  intro small
  have fin : FiniteCharacter.finiteCases (holds rows keep base) :=
    fun ids => to_sheet _ _ _ _ ok (small ids)
  obtain ⟨o,good⟩ := (FiniteCharacter.compact _ (tests rows keep base ok)).mpr fin
  exact from_sheet _ _ _ _ ok o (fun i _ => good i)

theorem conflict (ok : sound base) :
    ¬unified rows keep base ↔
      ∃ ids : List I, ¬solves rows keep base (fun i => i ∈ ids) := by
  rw [compact rows keep base ok]
  exact Classical.not_forall

theorem unrestricted :
    (∃ g o, sound g ∧ ∀ i, agrees (rows i) g o) ↔
      ∀ ids : List I, ∃ g o, sound g ∧ ∀ i ∈ ids, agrees (rows i) g o := by
  constructor
  · rintro ⟨g,o,h,a⟩ ids
    exact ⟨g,o,h,fun i _ => a i⟩
  intro pass
  have h : unified rows (fun _ => False) Identity.answer := by
    apply (compact _ _ _ standard_sound).mpr
    intro ids
    obtain ⟨g,o,ok,e⟩ := pass ids
    exact ⟨g,o,ok,fun _ bad => bad.elim,e⟩
  obtain ⟨g,o,ok,_,e⟩ := h
  exact ⟨g,o,ok,fun i => e i trivial⟩

end Obligations.Audit.BookFill.Sparse
