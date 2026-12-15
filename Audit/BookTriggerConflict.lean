import Audit.BookTriggerEvidence
namespace Obligations.Audit.BookTrigger
open PerformanceTerm ConditionalPerformance UnilateralExercise

def possible (xs : List Trigger) (rs : List Request) :=
  ∃ fs, matchesAll xs rs fs

def check (xs : List Trigger) (rs : List Request) :=
  rs.all fun r => decide (result xs (canonical rs) r.day r.last = r.expected)

theorem check_iff (xs : List Trigger) (rs : List Request) :
    check xs rs = true ↔ possible xs rs := by
  rw [possible,canonical_iff]
  simp [check,matchesAll,List.all_eq_true]

theorem restrict {xs : List Trigger} {rs ss : List Request} (h : possible xs rs)
    (sub : ∀ r ∈ ss, r ∈ rs) : possible xs ss := by
  obtain ⟨fs,m⟩ := h
  exact ⟨fs,fun r t => m r (sub r t)⟩

theorem pairwise_iff (xs : List Trigger) (rs : List Request) :
    possible xs rs ↔ ∀ r ∈ rs, ∀ s ∈ rs, possible xs [r,s] := by
  constructor
  · intro h r m s u
    apply restrict h
    intro w v
    simp at v
    rcases v with rfl|rfl <;> assumption
  intro pairs
  apply (canonical_iff _ _).mpr
  intro r m
  have two (s : Request) (u : s ∈ rs) :
      result xs (canonical [r,s]) r.day r.last = r.expected :=
    (canonical_iff _ _).mp (pairs r m s u) r (by simp)
  have pick : ∃ s ∈ rs, covers (canonical rs) r.day r.last ↔
      covers (canonical [r,s]) r.day r.last := by
    by_cases c : covers (canonical rs) r.day r.last
    · obtain ⟨s,u,v⟩ := (needed_iff _ _ _).mp c
      exact ⟨s,u,iff_of_true c ((needed_iff _ _ _).mpr ⟨s,by simp,v⟩)⟩
    refine ⟨r,m,iff_of_false c ?_⟩
    intro g
    obtain ⟨s,u,v⟩ := (needed_iff _ _ _).mp g
    simp at u
    subst s
    exact c ((needed_iff _ _ _).mpr ⟨r,m,v⟩)
  obtain ⟨s,u,same⟩ := pick
  rw [← two s u,result_rule,result_rule]
  have equal (fs : List AbsenceFinding) :
      fs.any (fun f => f.availableOn ≤ r.day && r.last ≤ f.coversThrough) = true ↔
      covers fs r.day r.last := by simp [covers,List.any_eq_true]
  rw [← equal,← equal] at same
  have b {a b : Bool} (h : a = true ↔ b = true) : a = b := by cases a <;> cases b <;> simp_all
  rw [b same]

end Obligations.Audit.BookTrigger
