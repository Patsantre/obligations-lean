import Audit.BookCoherenceStable
namespace Obligations.Audit.BookCoherence.Filings
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookFiling
variable {T : Type} (c : BookFiling.Case) (r : Profile)

namespace Tests

def a : History := ⟨⟨2,2,0,by decide⟩,⟨7,0⟩,⟨8,0⟩,()⟩
def b : History := ⟨⟨2,5,0,by decide⟩,⟨7,0⟩,⟨8,0⟩,()⟩
def d : History := ⟨⟨2,5,0,by decide⟩,⟨7,0⟩,⟨9,0⟩,()⟩
def z : History := ⟨⟨5,5,0,by decide⟩,⟨7,0⟩,⟨9,0⟩,()⟩

def day (x : History) := x.knownThrough.day
def early (x : History) := x = a ∨ x = b
def late (x : History) := x = d ∨ x = z
def all (x : History) := early x ∨ late x
abbrev file := sample 2

theorem separate :
    uniform (refs file) (moving file) (marks day) r early ∧
    uniform (refs file) (moving file) (marks day) r late := by
  constructor
  · apply (choices ..).mpr
    refine ⟨fun _ => 2,?_,fun _ _ _ _ _ => rfl⟩
    rintro x (rfl|rfl) <;> constructor <;> decide
  apply (choices ..).mpr
  refine ⟨fun _ => 5,?_,fun _ _ _ _ _ => rfl⟩
  rintro x (rfl|rfl) <;> constructor <;> decide

theorem conflict :
    works (refs file) (moving file) all r ∧
    ¬ uniform (refs file) (moving file) (marks day) r all := by
  constructor
  · apply (local_iff ..).mpr
    rintro x ((rfl|rfl)|(rfl|rfl)) <;> decide
  intro h
  have ha : all a := .inl (.inl rfl)
  have hb : all b := .inl (.inr rfl)
  have hd : all d := .inr (.inl rfl)
  have hz : all z := .inr (.inr rfl)
  have path : Chain day all z a := .trans (.edge hz hd (.inl rfl))
    (.trans (.edge hd hb (.inr rfl)) (.edge hb ha (.inl rfl)))
  have bad : 5 ≤ 2 := (chain_iff ..).mp h z hz a ha path
  omega

theorem independent :
    uniform (refs file) (moving file) (marks id) sarbash all :=
  (fresh ..).mpr (conflict sarbash).1

end Tests

end Obligations.Audit.BookCoherence.Filings
