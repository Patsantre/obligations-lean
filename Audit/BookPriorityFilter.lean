import Audit.BookPrioritySearch
namespace Obligations.Audit.BookPriority

open Consistency Composition
variable {H R N C F O : Type} (m : Model H R N C F O)
  (resolve : Assessment H R → Result)

def openQuestion : Result → Prop
  | .unknown _ | .exhausted => True
  | _ => False

/-- Только выводы общей нормы. При выборе иной нормы её содержание
должно проверяться в соответствующей предметной модели. -/
def general : Model H R N C F (Option O) where
  admissible a := resolve a = .chosen .obligations → m.admissible a
  possible a out :=
    (resolve a = .chosen .obligations ∧ ∃ x, out = some x ∧ m.possible a x) ∨
    (resolve a ≠ .chosen .obligations ∧ out = none)
  derives a n c f := resolve a = .chosen .obligations ∧ m.derives a n c f
  satisfies out c f := ∃ x, out = some x ∧ m.satisfies x c f
  gap a c := openQuestion (resolve a) ∨ (resolve a = .chosen .obligations ∧ m.gap a c)

variable (a : Assessment H R)

theorem selected (x : O) :
    Witness (general m resolve) a (some x) ↔
      resolve a = .chosen .obligations ∧ Witness m a x := by
  constructor
  · rintro ⟨(⟨yes,y,e,p⟩|⟨_,bad⟩),all⟩
    · cases e
      refine ⟨yes,p,?_⟩
      intro n c f h
      obtain ⟨_,eq,s⟩ := all n c f ⟨yes,h⟩
      cases eq
      exact s
    · cases bad
  rintro ⟨yes,p,all⟩
  exact ⟨.inl ⟨yes,x,rfl,p⟩,fun n c f h => ⟨x,rfl,all n c f h.2⟩⟩

theorem displaced : Witness (general m resolve) a none ↔ resolve a ≠ .chosen .obligations := by
  constructor
  · rintro ⟨(⟨_,_,e,_⟩|⟨ne,_⟩),_⟩
    · cases e
    · exact ne
  exact fun ne => ⟨.inr ⟨ne,rfl⟩,fun _ _ _ h => False.elim (ne h.1)⟩

theorem unknown_gap (l : Level) (e : resolve a = .unknown l) (c : C) :
    (general m resolve).gap a c ∧ ∀ n f, ¬ (general m resolve).derives a n c f := by
  refine ⟨.inl (by rw [e]; trivial),fun _ _ h => ?_⟩
  cases e.symm.trans h.1

theorem filtered (joint : JointlyRealizable m) : JointlyRealizable (general m resolve) := by
  intro b ok
  by_cases on : resolve b = .chosen .obligations
  · obtain ⟨x,h⟩ := joint b (ok on)
    exact ⟨some x,(selected m resolve b x).mpr ⟨on,h⟩⟩
  exact ⟨none,(displaced m resolve b).mpr on⟩

end Obligations.Audit.BookPriority
