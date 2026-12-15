import Audit.BookVersions
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

abbrev Cell (I : Type) := I × Axis
abbrev Sheet (I : Type) := ParagraphFields.Outcome (Cell I) (fun _ => Nat)
abbrev Line (I : Type) := ParagraphFields.Report (Cell I) (fun _ => Nat)

variable [DecidableEq I] (docs : I → Inputs) (link : I → I → Topic → Bool)

def line (i : I) (x : Choice) : Line I :=
  fun k => if i = k.1 ∨ link i k.1 (kind k.2) = true then some (value (docs i) x k.2) else none

def menus (i : I) := (options (docs i)).map (line docs link i)

theorem member (i : I) (z : Line I) : z ∈ menus docs link i ↔
    ∃ x, Documents.allowed (docs i) x ∧ line docs link i x = z := by
  simp only [menus,List.mem_map,options_exact]

theorem extends_line (i : I) (x : Choice) (o : Sheet I) :
    extendsReport o (line docs link i x) ↔
      ∀ j k, (i = j ∨ link i j (kind k) = true) → o (j,k) = value (docs i) x k := by
  constructor
  · intro h j k e
    exact h (j,k) _ (if_pos e)
  rintro h ⟨j,k⟩ v hit
  simp only [line] at hit
  split at hit
  · next e => exact (h j k e).trans (Option.some.inj hit)
  contradiction

theorem closed : pairs (menus docs link) (minimum (Cell I)) := by
  intro i x hx _ y hy _
  obtain ⟨u,hu,rfl⟩ := (member ..).mp hx
  obtain ⟨v,hv,rfl⟩ := (member ..).mp hy
  refine ⟨_,(member ..).mpr ⟨meet u v,meet_allowed _ _ _ hu hv,rfl⟩,?_⟩
  rintro ⟨j,k⟩ w e
  simp only [line] at e ⊢
  split at e
  · next on =>
      rw [if_pos on,if_pos on]
      exact ⟨_,_,rfl,rfl,(value_meet _ _ _ k).symm.trans (Option.some.inj e)⟩
  contradiction

end Obligations.Audit.BookFill.Versions
