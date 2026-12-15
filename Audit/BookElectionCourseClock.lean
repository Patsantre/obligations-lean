import Audit.BookQueuePeriodsComplete
import Audit.BookStartTests
namespace Obligations.Audit.BookElectionCourse
open BookSlot BookStart ChoiceTiming ChoiceOfPerformance Consistency
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Picked := Nat × Bool
abbrev Rows := List (Row Bool)
variable (h : Holder) (c : Course) (rs : Rows)

def limit : Deadline (terms h).holder := .prescribed (.fixed ⟨c.due,c.due,by exact Nat.le_refl _⟩)
def active (d : Nat) := validRows (terms h) (limit h c) {} c.formed d rs
def finalDay := rs.foldr (fun r n => max (r.event.form.day.getD 0) n) 0
def full := active h c rs (finalDay rs)

theorem bound (v : Row Bool) (m : v ∈ rs) : v.event.form.day.getD 0 ≤ finalDay rs := by
  induction rs with
  | nil => contradiction
  | cons y ys ih =>
    change _ ≤ max _ (finalDay ys)
    rcases List.mem_cons.mp m with rfl | u
    · exact Nat.le_max_left ..
    exact Nat.le_trans (ih u) (Nat.le_max_right ..)

theorem restrict (d : Nat) (x : Entry (terms h)) :
    x ∈ active h c rs d ↔ x ∈ full h c rs ∧ x.pick.day ≤ d := by
  by_cases le : d ≤ finalDay rs
  · exact slice _ _ _ _ _ _ _ le x
  have small (u : x ∈ active h c rs d) : x.pick.day ≤ finalDay rs := by
    obtain ⟨v,m,k,_⟩ := (valid_iff ..).mp u
    have a := bound rs v m
    rw [(at_date _ _ _ _ _ _ _ k).1] at a
    exact a
  have eq : x ∈ full h c rs ↔ x ∈ active h c rs d ∧ x.pick.day ≤ finalDay rs :=
    slice _ _ _ _ _ _ _ (by omega) x
  rw [eq]
  exact ⟨fun u => ⟨⟨u,small u⟩,Nat.le_trans (small u) (by omega)⟩,fun u => u.1.1⟩

def history (p : Picked) (d : Nat) : Option Bool :=
  if p.1 ≤ d then some p.2 else none

def explains (p : Picked) :=
  ∃ (t : Entry (terms h) → Nat) (x : Entry (terms h)),
    p.1 = x.pick.day ∧ legalClock (full h c rs) t ∧ leads (full h c rs) x t ∧
    ∀ d, (d < p.1 → active h c rs d = []) ∧
      (p.1 ≤ d → leads (active h c rs d) x t ∧ witnessAt x d (history p d))

theorem explainsExact (p : Picked) :
    explains h c rs p ↔ p ∈ answers (full h c rs) := by
  constructor
  · rintro ⟨t,x,e,v,l,all⟩
    have w := ((all p.1).2 (Nat.le_refl _)).2
    have eq := (ChoiceCalendarOrder.declaration_exact ..).mp w
    simp [history] at eq
    exact List.mem_map.mpr ⟨x,(mem_winners ..).mpr ((possible ..).mpr ⟨t,v,l⟩),
      Prod.ext e.symm eq.symm⟩
  intro u
  obtain ⟨x,k,rfl⟩ := List.mem_map.mp u
  obtain ⟨t,v,l⟩ := (possible ..).mp ((mem_winners ..).mp k)
  refine ⟨t,x,rfl,v,l,fun d => ⟨?_,?_⟩⟩
  · change d < x.pick.day → _
    intro early
    cases a : active h c rs d with
    | nil => rfl
    | cons y ys =>
      have m : y ∈ active h c rs d := by rw [a];simp
      obtain ⟨r,b⟩ := (restrict h c rs d y).mp m
      have := l.2 y r
      omega
  intro seen
  refine ⟨⟨(restrict h c rs d x).mpr ⟨l.1,seen⟩,fun y m => l.2 y ((restrict h c rs d y).mp m).1⟩,?_⟩
  exact (ChoiceCalendarOrder.declaration_exact ..).mpr (if_pos seen)

end Obligations.Audit.BookElectionCourse
