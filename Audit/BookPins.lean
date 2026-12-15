import Audit.BookFullScope
namespace Obligations.Audit.BookPins
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants IdentityCompact
variable {I C E H R K : Type} {V : K → Type}
variable (refs : I → Reference C E) (d : Data refs H R K V) (a : Assessment H R)
variable (valid : ∀ i, validUse (row refs d i) a)

def localOK (i : I) (x : Answer refs d (index refs i)) :=
  Witness (localAt refs d (index refs i)).model (inputs refs d a (index refs i)) x

def forces (i : I) (k : K) (v : V k) :=
  d.active i a = true ∧ ∀ x, localOK refs d a i x → d.write i x k = some v

def pinned (k : K) (v : V k) := ∃ i, forces refs d a i k v

def agrees := ∀ k x y, pinned refs d a k x → pinned refs d a k y → x = y

def variableRow (i : I) := fixed (number refs (index refs i)) = false

theorem classification (i : I) :
    variableRow refs i ↔ (refs i).number = ⟨.security,4⟩ ∨ (refs i).number = ⟨.security,11⟩ ∨
      (refs i).number = ⟨.security,19⟩ ∨ (refs i).number = ⟨.security,21⟩ := by
  let check := fun p : Paragraph => match p with
    | ⟨.security,⟨4,_⟩⟩ | ⟨.security,⟨11,_⟩⟩ | ⟨.security,⟨19,_⟩⟩ | ⟨.security,⟨21,_⟩⟩ => true
    | _ => false
  have all : ParagraphReview.paragraphs.all (fun p =>
      decide (fixed (ParagraphSources.leader p) = false) == check p) = true := rfl
  change fixed (ParagraphSources.leader (refs i).number) = false ↔ _
  have eq := List.all_eq_true.mp all (refs i).number (ParagraphReview.covers _)
  rw [← decide_eq_true_iff (fixed (ParagraphSources.leader (refs i).number) = false),eq_of_beq eq]
  generalize (refs i).number = p
  dsimp [check]
  split
  · exact iff_of_true rfl (.inl rfl)
  · exact iff_of_true rfl (.inr (.inl rfl))
  · exact iff_of_true rfl (.inr (.inr (.inl rfl)))
  · exact iff_of_true rfl (.inr (.inr (.inr rfl)))
  · constructor
    · intro bad; cases bad
    · rename_i h1 h2 h3 h4
      rintro (rfl|rfl|rfl|rfl)
      · exact (h1 (by decide) rfl).elim
      · exact (h2 (by decide) rfl).elim
      · exact (h3 (by decide) rfl).elim
      · exact (h4 (by decide) rfl).elim

theorem exists_local (i : I) (on : d.active i a = true)
    (ok : validUse (row refs d i) a) : ∃ x, localOK refs d a i x :=
  (localAt refs d (index refs i)).registered.realizable (entry _).proved _ (ok on).1

theorem forced_of_fixed (i : I) (on : d.active i a = true)
    (ok : validUse (row refs d i) a) (fixedRow : ¬ variableRow refs i)
    (x : Answer refs d (index refs i)) (w : localOK refs d a i x)
    (k : K) (v : V k) (hit : d.write i x k = some v) : forces refs d a i k v := by
  refine ⟨on,fun y wy => ?_⟩
  have yes : fixed (number refs (index refs i)) = true := by
    cases t : fixed (number refs (index refs i))
    · exact False.elim (fixedRow t)
    · rfl
  have eq : d.write i x = d.write i y :=
    (ok on).2 x y w wy (fixed_same _ yes _ _ _ _ (ok on).1 w wy)
  rw [← eq,hit]

end Obligations.Audit.BookPins
