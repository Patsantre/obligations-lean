import Audit.BookElectionCourseTest
namespace Obligations.Audit.BookElectionCourse
open BookSlot BookStart ChoiceTiming ChoiceOfPerformance Consistency
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem oneDay (x : Version) (i : Option Nat) (p q : Picked)
    (u : p ∈ choices x i) (v : q ∈ choices x i) : p.1 = q.1 := by
  obtain ⟨a,l,rfl⟩ := List.mem_map.mp u
  obtain ⟨b,r,rfl⟩ := List.mem_map.mp v
  obtain ⟨al,h⟩ := (mem_winners ..).mp l
  obtain ⟨bl,k⟩ := (mem_winners ..).mp r
  specialize h b bl
  specialize k a al
  change a.pick.day = b.pick.day
  omega

abbrev Index := Version × Option Nat
def allows (j : Index) (p : Picked) :=
  explains j.1.2.holder j.1.2.course (actions j.1 j.2) p

theorem allowed (j : Index) (p : Picked) :
    allows j p ↔ p ∈ choices j.1 j.2 := explainsExact ..

def commonPick (js : List Index) := ∃ p, ∀ j ∈ js, allows j p

theorem jointExact (js : List Index) :
    commonPick js ↔ ∀ j ∈ js, ∀ k ∈ js, ∃ p, allows j p ∧ allows k p := by
  constructor
  · rintro ⟨p,h⟩ j u k v
    exact ⟨p,h j u,h k v⟩
  intro all
  cases js with
  | nil => exact ⟨(0,false),by simp⟩
  | cons a rest =>
    have first : a ∈ a :: rest := by simp
    obtain ⟨p,ok,_⟩ := all a first a first
    have fixed (j : Index) (u : j ∈ a :: rest) (q : Picked) (v : allows j q) : q.1 = p.1 := by
      obtain ⟨m,l,r⟩ := all j u a first
      exact (oneDay _ _ q m ((allowed ..).mp v) ((allowed ..).mp l)).trans
        (oneDay _ _ m p ((allowed ..).mp r) ((allowed ..).mp ok))
    by_cases yes : ∀ j ∈ a :: rest, allows j p
    · exact ⟨p,yes⟩
    have miss : ∃ j ∈ a :: rest, ¬ allows j p := by
      apply Classical.byContradiction
      intro no
      exact yes (fun j u => Classical.byContradiction (fun neg => no ⟨j,u,neg⟩))
    obtain ⟨j,u,bad⟩ := miss
    refine ⟨(p.1,!p.2),?_⟩
    intro k v
    obtain ⟨q,l,r⟩ := all j u k v
    have same := fixed j u q l
    have diff : q.2 ≠ p.2 := fun eq => bad (Prod.ext same eq ▸ l)
    have other : q.2 = !p.2 := by cases a' : q.2 <;> cases b' : p.2 <;> simp [a',b'] at diff ⊢
    exact (show q = (p.1,!p.2) from Prod.ext same other) ▸ r

def compatible (js : List Index) := js.all fun j => js.all fun k =>
  (choices j.1 j.2).any fun p => decide (p ∈ choices k.1 k.2)

theorem compatibleExact (js : List Index) : compatible js = true ↔ commonPick js := by
  rw [jointExact]
  simp only [compatible,List.all_eq_true,List.any_eq_true,decide_eq_true_eq,allowed]

end Obligations.Audit.BookElectionCourse
