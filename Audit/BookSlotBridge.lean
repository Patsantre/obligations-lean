import Audit.BookSlotTime
namespace Obligations.Audit.BookSlot
open ChoiceOfPerformance ChoiceTiming PerformanceTerm Consistency Composition

open ChoiceCalendarOrder
variable {P : Type} (a : ChoiceOfPerformance.Alternative P) [DecidablePred a.available]
  (lim : Deadline a.holder) (cal : Calendar) (formed cut : Nat) (rs : List (Row P))

theorem recorded_iff (e : Election a) :
    recorded a lim cal formed cut (rs.map Row.event) e ↔
      ∃ s, (⟨s,e⟩ : Entry a) ∈ validRows a lim cal formed cut rs := by
  constructor
  · rintro ⟨v,m,h⟩
    obtain ⟨u,n,rfl⟩ := List.mem_map.mp m
    exact ⟨u.span,(valid_iff ..).mpr ⟨u,n,h,rfl⟩⟩
  rintro ⟨s,m⟩
  obtain ⟨u,n,h,_⟩ := (valid_iff ..).mp m
  exact ⟨u.event,List.mem_map.mpr ⟨u,n,rfl⟩,h⟩

theorem earliest_day (x : Entry a) (h : x ∈ candidates a lim cal formed rs cut) :
    earliest a lim cal formed cut (rs.map Row.event) x.pick := by
  obtain ⟨m,first⟩ := (mem_winners ..).mp h
  refine ⟨(recorded_iff ..).mpr ⟨x.span,m⟩,?_⟩
  intro e recd
  obtain ⟨s,g⟩ := (recorded_iff ..).mp recd
  rcases first _ g with d|⟨d,_⟩
  · exact Nat.le_of_lt d
  exact Nat.le_of_eq d

theorem unbounded (free : ∀ r ∈ rs, r.span.lo = 0) (e : Election a) :
    (∃ s, (⟨s,e⟩ : Entry a) ∈ candidates a lim cal formed rs cut) ↔
      earliest a lim cal formed cut (rs.map Row.event) e := by
  constructor
  · rintro ⟨s,h⟩
    exact earliest_day _ _ _ _ _ _ _ h
  rintro ⟨r,minimal⟩
  obtain ⟨s,m⟩ := (recorded_iff ..).mp r
  refine ⟨s,(mem_winners ..).mpr ⟨m,?_⟩⟩
  obtain ⟨v,h,_,q⟩ := (valid_iff ..).mp m
  intro y g
  have b := minimal y.pick ((recorded_iff ..).mpr ⟨y.span,g⟩)
  have z : s.lo = 0 := (congrArg Span.lo q.symm).trans (free v h)
  change e.day < y.pick.day ∨ e.day = y.pick.day ∧ s.lo ≤ y.span.hi
  omega

theorem undecided :
    candidates a lim cal formed rs cut = [] ↔
      electionAsOf a lim cal formed cut (rs.map Row.event) = none := by
  rw [candidates,empty_iff,no_election_iff]
  constructor
  · intro h e g
    obtain ⟨s,m⟩ := (recorded_iff ..).mp g
    rw [h] at m; contradiction
  intro h
  cases eq : validRows a lim cal formed cut rs with
  | nil => rfl
  | cons x xs =>
    exact False.elim (h x.pick ((recorded_iff ..).mpr ⟨x.span,by rw [eq]; exact List.mem_cons_self ..⟩))

end Obligations.Audit.BookSlot
