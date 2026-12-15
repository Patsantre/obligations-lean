import Audit.BookProfile
import Audit.RegistryIdentitySearch

namespace Obligations.Audit.BookReadings
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity
variable {I C E H K : Type} {V : K → Type}

structure Plan (refs : I → Reference C E) (H K : Type) (V : K → Type) where
  args : (s : Slot refs) → (entry (number refs s)).schema.Parameters
  facts : (s : Slot refs) → H → (instanceAt (number refs s) (args s)).History
  terms : C → E → Terms
  active : I → Assessment H Unit → Bool
  write : (i : I) → (instanceAt (number refs (index refs i)) (args (index refs i))).Outcome →
    ParagraphFields.Report K V

def factsOnly (a : Assessment H Profile) : Assessment H Unit :=
  ⟨a.history,a.cut,a.knownThrough,()⟩

variable (refs : I → Reference C E) (d : Plan refs H K V)
  (domain : Assessment H Profile → Prop) (a : Assessment H Profile)

def terms (s : Slot refs) := d.terms s.val.2.1 s.val.2.2.1

def data : Data refs H Profile K V where
  args := d.args
  facts := d.facts
  reading s r := select (number refs s) (d.args s) r (terms refs d s)
  active i t := d.active i (factsOnly t)
  write := d.write

def registry := RegistryIdentity.model refs (data refs d) domain

theorem applied (s : Slot refs) :
    cast (typed (number refs s) (d.args s)) (inputs refs (data refs d) a s).reading =
      choose a.reading (terms refs d s) (axis (number refs s)) := restored ..

theorem uniform (s u : Slot refs) (e : axis (number refs s) = axis (number refs u))
    (scope : (axis (number refs u) ≠ .clause ∧ axis (number refs u) ≠ .priority) ∨
      (s.val.2.1 = u.val.2.1 ∧ s.val.2.2.1 = u.val.2.2.1)) :
    cast (congrArg Kind e)
      (cast (typed (number refs s) (d.args s)) (inputs refs (data refs d) a s).reading) =
      cast (typed (number refs u) (d.args u)) (inputs refs (data refs d) a u).reading := by
  rw [applied,applied]
  have changeAxis (x y : Axis) (eq : x = y) :
      cast (congrArg Kind eq) (choose a.reading (terms refs d s) x) =
        choose a.reading (terms refs d s) y := by subst y; rfl
  rw [changeAxis _ _ e]
  rcases scope with ⟨c,p⟩|⟨c,p⟩
  · exact constant _ _ _ _ c p
  · unfold terms
    rw [c,p]

theorem unchanged (i : I) (r : Profile) :
    (data refs d).active i {a with reading := r} = (data refs d).active i a := rfl

theorem axis_at (i : I) : axis (number refs (index refs i)) = axis (refs i).number :=
  same_axis _

theorem gap_at (i : I) (c : (localAt refs (data refs d) (index refs i)).Claim) :
    (registry refs d domain).gap a ⟨i,c⟩ ↔ d.active i (factsOnly a) = true ∧
      (localAt refs (data refs d) (index refs i)).model.gap
        (inputs refs (data refs d) a (index refs i)) c := Iff.rfl

end Obligations.Audit.BookReadings
