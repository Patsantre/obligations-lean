import Audit.BookLocalGlobalActual
import Audit.BookEndCutsComplete

namespace Obligations.Audit.BookJointTheory
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings BookCoherence
open BookGround
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {I C E H K T : Type} {V : K → Type}
variable (refs : I → Reference C E) (p : Plan refs H K V)
  (tag : Assessment H Unit → K → T) (r : Profile) (scope : Assessment H Unit → Prop)
local notation "W" => World refs p T
local notation "Q" => Subtype scope × I
local notation "OK" => fits refs p tag r scope

/-- A selection can be infinite and need not be decidable. -/
def meets (take : Q → Prop) (w : W) :=
  ∀ q, take q → answers refs p tag r q.1.val q.2 w

def entails (theory : Prop) (take : Q → Prop) (law : W → Prop) :=
  theory → ∀ w, meets refs p tag r scope take w → law w

def consistent (theory : Prop) :=
  ∀ (a b : Q → Prop) (law : W → Prop),
    entails refs p tag r scope theory a law →
    ¬ entails refs p tag r scope theory b (fun w => ¬ law w)

theorem exactCriterion (theory : Prop) :
    consistent refs p tag r scope theory ↔ theory ∧ ∃ w, OK w := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro empty
    apply h (fun _ => True) (fun _ => True) (fun _ => True) (fun _ _ _ => trivial)
    intro t w all _
    exact empty ⟨t,w,fun b hb i => all (⟨b,hb⟩,i) trivial⟩
  · rintro ⟨t,w,hw⟩ a b law pos neg
    have sub : ∀ s, meets refs p tag r scope s w :=
      fun _ q _ => hw q.1.val q.1.property q.2
    exact neg t w (sub b) (pos t w (sub a))

def closed (theory : Prop) :=
  certified refs p tag r scope ∧ consistent refs p tag r scope theory ∧
  ∃ w, OK w ∧
    (∀ (s : Q → Prop) (law : W → Prop), entails refs p tag r scope theory s law → law w) ∧
    (∀ k t v, publish refs p tag r scope w k t = some v ↔ reports refs p tag r scope w k t v) ∧
    ∀ k t x y, reports refs p tag r scope w k t x → reports refs p tag r scope w k t y → x = y

theorem close {theory : Prop} (proof : theory) (h : certified refs p tag r scope) :
    closed refs p tag r scope theory := by
  obtain ⟨w,ok,_⟩ := h.2.2.2.2.2.1
  refine ⟨h,(exactCriterion ..).mpr ⟨proof,w,ok⟩,w,ok,?_,publish_exact _ _ _ _ _ w ok,?_⟩
  · exact fun _ _ e => e proof w (fun q _ => ok q.1.val q.1.property q.2)
  · intro k t x y hx hy
    exact (reports_value _ _ _ _ _ w ok k t x hx).symm.trans
      (reports_value _ _ _ _ _ w ok k t y hy)

end Obligations.Audit.BookJointTheory
