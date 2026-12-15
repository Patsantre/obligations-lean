import Audit.BookExaminationEngine
namespace Obligations.Audit.BookExamination
open IndependentGuarantee IndependentGuarantee.Examination IndependentGuarantee.Presentation
open PerformanceTerm
open Surety (Moment)
variable {K P : Type}

def uncertain (t : Moment) (xs : List (Packet K P)) (x : Arrival) :=
  ∃ p ∈ xs, skipPacket p t = false ∧ certain p = false ∧
    p.arrival (.atMoment t) = .ok x

theorem pair (a x b : Arrival) :
    below (join a x) b ↔ below a b ∧ below x b := by
  simpa [finish] using upper a [x] b

theorem boundaries (t : Moment) (xs : List (Packet K P)) (r s : Data K P) (b : Arrival)
    (ok : run t xs r = .ok s) :
    (below s.fst b → below r.fst b) ∧
    (below s.snd.snd.fst b ↔ below r.snd.snd.fst b ∧ ∀ x, uncertain t xs x → below x b) := by
  induction xs generalizing r with
  | nil =>
    have eq : r = s := Except.ok.inj ok
    simp [eq,uncertain]
  | cons p xs ih =>
    unfold run at ok
    rw [List.forIn.loop] at ok
    cases sk : skipPacket p t
    case true =>
      simp [step,sk,bind,Except.bind,pure,Except.pure] at ok
      simpa [uncertain,sk] using ih _ ok
    cases e : p.arrival (.atMoment t) with
    | error err => simp [step,sk,e,bind,Except.bind,pure,Except.pure,Except.mapError] at ok
    | ok a =>
      cases c : certain p
      case true =>
        cases v : p.accompaniesRequest == some true <;>
          simp [step,sk,e,c,v,bind,Except.bind,pure,Except.pure,Except.mapError] at ok <;>
          obtain ⟨le,eq⟩ := ih _ ok <;>
          exact ⟨fun h => ((pair _ _ _).mp (le h)).1,by simpa [uncertain,sk,c] using eq⟩
      cases v : p.accompaniesRequest == some true <;>
        simp [step,sk,e,c,v,bind,Except.bind,pure,Except.pure,Except.mapError] at ok <;>
        obtain ⟨le,eq⟩ := ih _ ok <;>
        refine ⟨le,?_⟩ <;>
        simp [eq,pair,uncertain,sk,c,e,and_assoc]
      all_goals
        intro _
        constructor
        · rintro ⟨hb,f⟩ x (rfl | ⟨u,m,j,k,l⟩)
          · exact hb
          exact f x u m j k l
        intro f
        exact ⟨f a (.inl rfl),fun x u m j k l => f x (.inr ⟨u,m,j,k,l⟩)⟩

end Obligations.Audit.BookExamination
