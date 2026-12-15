import Audit.RegistryIdentity

namespace Obligations.Audit.RegistryIdentity
open Consistency Composition Paragraphs ParagraphSources ParagraphFields LocalVariants RegistrySearch
open Surety (Moment)
variable {I C E H R K : Type} {V : K → Type}

structure Data (refs : I → Reference C E) (H R K : Type) (V : K → Type) where
  args : (s : Slot refs) → (entry (number refs s)).schema.Parameters
  facts : (s : Slot refs) → H → (instanceAt (number refs s) (args s)).History
  reading : (s : Slot refs) → R → (instanceAt (number refs s) (args s)).Reading
  active : I → Assessment H R → Bool
  write : (i : I) → (instanceAt (number refs (index refs i)) (args (index refs i))).Outcome →
    Report K V

variable (refs : I → Reference C E) (d : Data refs H R K V)
  (domain : Assessment H R → Prop) (a : Assessment H R)

abbrev localAt (s : Slot refs) := instanceAt (number refs s) (d.args s)
abbrev Answer (s : Slot refs) := (localAt refs d s).Outcome

def inputs (s : Slot refs) : Assessment (localAt refs d s).History (localAt refs d s).Reading :=
  ⟨d.facts s a.history,s.val.2.2.2.1,s.val.2.2.2.2,d.reading s a.reading⟩

def row (i : I) : Use H R K V :=
  ⟨number refs (index refs i),d.args (index refs i),fun t => d.active i t = true,
    fun t => inputs refs d t (index refs i),d.write i⟩

theorem registered (i : I) :
    Specializes (RegistryModel.source (row refs d) i).model (entry (refs i).number).statement := by
  rw [← original refs i]
  exact (localAt refs d (index refs i)).registered

abbrev Result := RegistryModel.Result (row refs d)

def coherent (out : Result refs d) :=
  ∃ assigned : (s : Slot refs) → Option (Answer refs d s), ∀ i,
    d.active i a = true → out.2 i = assigned (index refs i)

def model :=
  let base := RegistryModel.model (row refs d) domain
  { base with possible := fun t out => base.possible t out ∧ coherent refs d t out }

theorem witness (out : Result refs d) :
    Witness (model refs d domain) a out ↔
      Witness (RegistryModel.model (row refs d) domain) a out ∧ coherent refs d a out :=
  ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem gap (i : I) (c : (localAt refs d (index refs i)).Claim) :
    (model refs d domain).gap a ⟨i,c⟩ ↔ d.active i a = true ∧
      (localAt refs d (index refs i)).model.gap (inputs refs d a (index refs i)) c := Iff.rfl

def used (s : Slot refs) := ∃ i, index refs i = s ∧ d.active i a = true

def explains (o : Outcome K V) (s : Slot refs) (x : Answer refs d s) :=
  Witness (localAt refs d s).model (inputs refs d a s) x ∧
    ∀ i (eq : index refs i = s), d.active i a = true →
      extendsReport o (d.write i (eq.symm ▸ x))

def common (o : Outcome K V) :=
  ∀ s, used refs d a s → ∃ x, explains refs d a o s x

end Obligations.Audit.RegistryIdentity
