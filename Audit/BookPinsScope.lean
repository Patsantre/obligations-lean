import Audit.BookPinsGroups
namespace Obligations.Audit.BookPins
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants IdentityCompact
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E) (d : Data refs H R K V) (a : Assessment H R)
variable (valid : ∀ i, validUse (row refs d i) a)

def edge (s t : Slot refs) :=
  ∃ i j k v w, index refs i = s ∧ index refs j = t ∧
    freeWrite refs d a i k v ∧ freeWrite refs d a j k w ∧ v ≠ w

abbrev Component := Quot (edge refs d a)
def component (s : Slot refs) : Component refs d a := Quot.mk _ s

theorem separate : separates refs d a (component refs d a) :=
  fun i j k v w x y neq => Quot.sound ⟨i,j,k,v,w,rfl,rfl,x,y,neq⟩

theorem minimal {G : Type} (part : Slot refs → G) (ok : separates refs d a part) :
    ∃ assign : Component refs d a → G, ∀ s, assign (component refs d a s) = part s := by
  have respect : ∀ s t, edge refs d a s t → part s = part t := by
    rintro _ _ ⟨i,j,k,v,w,rfl,rfl,x,y,diff⟩
    exact ok i j k v w x y diff
  exact ⟨Quot.lift part respect,fun _ => rfl⟩

def certificate :=
  agrees refs d a ∧ ∀ g, group refs d a (component refs d a) g

theorem certificate_iff (domain : Assessment H R → Prop) (fallback : Outcome K V)
    (ok : ∀ i, validUse (row refs d i) a) :
    certificate refs d a ↔ ∃ out, Witness (model refs d domain) a out := by
  rw [BookPins.reduced _ _ _ _ ok,independent _ _ _ _ fallback (separate refs d a)]
  exact Iff.rfl

open BookReadings
variable (p : Plan refs H K V) (scope : Assessment H Unit → Prop)

theorem works_exact (r : Profile) (fallback : Outcome K V) :
    works refs p scope r ↔
      ∀ b, scope b → validAt refs p b r ∧ certificate refs (data refs p) (assess b r) := by
  constructor
  · rintro ⟨inputs,joint⟩ b h
    exact ⟨inputs b h,(certificate_iff _ _ _ (domain scope r) fallback (inputs b h)).mpr
      (joint (assess b r) ⟨h,rfl⟩)⟩
  · intro test
    refine ⟨fun b h => (test b h).1,?_⟩
    rintro ⟨history,cut,known,reading⟩ ⟨h,eq⟩
    change reading = r at eq
    subst reading
    obtain ⟨v,c⟩ := test ⟨history,cut,known,()⟩ h
    exact (certificate_iff _ _ _ (domain scope r) fallback v).mp c

theorem all105 {J : Type} (atKey : Paragraph → J → Address C E)
    (book : Plan (refsAt atKey) H K V) (fallback : Outcome K V) :
    (∀ b, scope b → ∀ js ks, completeTest atKey book sarbash b js ks) ↔
      ∀ b, scope b → validAt _ book b sarbash ∧
        certificate _ (data _ book) (assess b sarbash) := by
  rw [← all_paragraphs,works_exact _ _ _ _ fallback]

end Obligations.Audit.BookPins
