import Audit.BookHellyArchive
import Audit.BookBasisTests
namespace Obligations.Audit.BookHelly
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
open BookBasis BookFill BookFill.ChargeTests BookChronology
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable {J : Type} (journal : J → Lawsuits String String)

variable (m : Mode) (test : J → Pair → Bool)

def accepts (j : J) (v : Pair) := v ∈ space m ∧ test j v = true

theorem onPairs :
    pairs (accepts m test) ↔ ∀ i j, ∃ v,
      explains part objected intact yes seq m test journal [i,j] v := by
  simp only [pairs,accepts,←candidates_exact,BookBasis.candidates,List.mem_filter,List.all_eq_true]
  constructor
  · intro h i j
    obtain ⟨v,⟨b,x⟩,_,y⟩ := h i j
    exact ⟨v,b,by simp [x,y]⟩
  intro h i j
  obtain ⟨v,b,g⟩ := h i j
  exact ⟨v,⟨b,g _ (.head _)⟩,b,g _ (.tail _ (.head _))⟩

theorem local105 (mix : Pair → Pair → Pair → Pair) (rule : stable (accepts m test) mix) :
    simultaneous part objected intact yes seq m test journal ↔
      ∀ i j, ∃ v, explains part objected intact yes seq m test journal [i,j] v := by
  constructor
  · rintro ⟨v,h,g⟩ i j
    exact ⟨v,h,fun k _ => g k⟩
  intro good
  have ps := (onPairs part objected intact yes seq journal m test).mpr good
  apply Classical.byContradiction
  intro bad
  obtain ⟨js,_,no⟩ := (BookBasis.obstruction ..).mp bad
  cases js with
  | nil => cases m <;> contradiction
  | cons i tail =>
    obtain ⟨v,h⟩ := finite _ mix rule ⟨(none,none)⟩ ps (i::tail)
    have mem : v ∈ BookBasis.candidates m test (i::tail) :=
      List.mem_filter.mpr ⟨(h i (.head _)).1,List.all_eq_true.mpr fun j b => (h j b).2⟩
    rw [no] at mem
    cases mem

end Obligations.Audit.BookHelly
