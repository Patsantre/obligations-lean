import Audit.BookProfileSearch

namespace Obligations.Audit.BookReadings
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity
variable {I C E H K : Type} {V : K → Type}
open LocalVariants IdentityCompact

variable (refs : I → Reference C E) (d : Plan refs H K V)
  (scope : Assessment H Unit → Prop) (allowed : Profile → Prop)

def defeats (tests : List (Test H I K)) :=
  (∀ t ∈ tests, scope t.input) ∧
  ∀ r, allowed r → ∃ t ∈ tests, ¬passesTest refs d r t

theorem obstruction :
    (¬ ∃ r, allowed r ∧ works refs d scope r) ↔
      ∃ tests, tests.length ≤ 128 ∧ defeats refs d scope allowed tests := by
  constructor
  · intro no
    have find (r : Profile) (h : allowed r) :
        ∃ t, scope t.input ∧ ¬passesTest refs d r t := by
      apply Classical.byContradiction
      intro none
      exact no ⟨r,h,(works_iff ..).mpr (fun t m =>
        Classical.byContradiction (fun fail => none ⟨t,m,fail⟩))⟩
    have build (xs : List Profile) :
        ∃ tests : List (Test H I K), tests.length ≤ xs.length ∧
          (∀ t ∈ tests, scope t.input) ∧
          ∀ r ∈ xs, allowed r → ∃ t ∈ tests, ¬passesTest refs d r t := by
      induction xs with
      | nil => exact ⟨[],Nat.le_refl _,by simp,by simp⟩
      | cons x xs ih =>
        obtain ⟨ts,len,ok,bad⟩ := ih
        by_cases on : allowed x
        · obtain ⟨t,m,f⟩ := find x on
          refine ⟨t::ts,Nat.succ_le_succ len,?_,?_⟩
          · intro u e
            rcases List.mem_cons.mp e with rfl|e
            · exact m
            · exact ok u e
          · intro r e h
            rcases List.mem_cons.mp e with rfl|e
            · exact ⟨t,.head _,f⟩
            obtain ⟨v,p,q⟩ := bad r e h
            exact ⟨v,.tail _ p,q⟩
        · refine ⟨ts,Nat.le.step len,ok,?_⟩
          intro r e h
          rcases List.mem_cons.mp e with rfl|e
          · exact False.elim (on h)
          · exact bad r e h
    obtain ⟨tests,len,ok,bad⟩ := build profiles
    exact ⟨tests,len,ok,fun r h => bad r (exhaustive r) h⟩
  · rintro ⟨tests,_,ok,bad⟩ ⟨r,on,w⟩
    obtain ⟨t,m,no⟩ := bad r on
    exact no ((works_iff ..).mp w t (ok t m))

theorem shared :
    (∃ r, allowed r ∧ works refs d scope r) ↔
      ∀ tests : List (Test H I K), tests.length ≤ 128 → (∀ t ∈ tests, scope t.input) →
        ∃ r, allowed r ∧ ∀ t ∈ tests, passesTest refs d r t := by
  constructor
  · rintro ⟨r,on,h⟩ tests _ ok
    exact ⟨r,on,fun t m => (works_iff ..).mp h t (ok t m)⟩
  · intro pass
    apply Classical.byContradiction
    intro no
    obtain ⟨tests,len,ok,bad⟩ := (obstruction refs d scope allowed).mp no
    obtain ⟨r,on,all⟩ := pass tests len ok
    obtain ⟨t,m,f⟩ := bad r on
    exact f (all t m)

theorem primary :
    works refs d scope sarbash ↔
      ∀ t, scope t.input → passesTest refs d sarbash t := works_iff ..

end Obligations.Audit.BookReadings
