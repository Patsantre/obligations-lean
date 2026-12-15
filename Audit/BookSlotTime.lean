import Audit.BookSlotBounds
namespace Obligations.Audit.BookSlot
open ChoiceOfPerformance ChoiceTiming PerformanceTerm Consistency Composition

variable {P : Type} (a : ChoiceOfPerformance.Alternative P) [DecidablePred a.available]
  (lim : Deadline a.holder) (cal : Calendar) (formed : Nat)

theorem at_date (v : Event P) (cut : Nat) (e : Election a)
    (ok : v.election a lim cal formed cut = some e) :
    v.form.day = some e.day ∧ formed ≤ e.day ∧ e.day ≤ cut ∧ e.selected = v.selected := by
  cases h : v.form.day with
  | none => simp [Event.election,h,bind,Option.bind] at ok
  | some d =>
    by_cases valid : formed ≤ d ∧ d ≤ cut
    · simp [Event.election,h,valid,guard,bind,Option.bind,pure] at ok
      repeat' split at ok
      all_goals first | contradiction | cases ok; exact ⟨rfl,valid.1,valid.2,rfl⟩
    simp [Event.election,h,valid,guard,bind,Option.bind,pure] at ok

theorem as_of (v : Event P) (cut later : Nat) (le : cut ≤ later) (e : Election a) :
    v.election a lim cal formed cut = some e ↔
      v.election a lim cal formed later = some e ∧ e.day ≤ cut := by
  have stable (hd : v.form.day = some e.day) (early : formed ≤ e.day) (inside : e.day ≤ cut) :
      v.election a lim cal formed cut = v.election a lim cal formed later := by
    simp [Event.election,hd,early,inside,Nat.le_trans inside le,guard,bind,Option.bind]
  constructor
  · intro h
    obtain ⟨d,l,r,_⟩ := at_date a lim cal formed _ _ _ h
    exact ⟨(stable d l r).symm.trans h,r⟩
  rintro ⟨h,u⟩
  obtain ⟨d,l,_,_⟩ := at_date a lim cal formed _ _ _ h
  exact (stable d l u).trans h

def validRows (cut : Nat) (rs : List (Row P)) :=
  rs.filterMap fun v => (v.event.election a lim cal formed cut).map (Entry.mk v.span)

theorem valid_iff (cut : Nat) (rs : List (Row P)) (x : Entry a) :
    x ∈ validRows a lim cal formed cut rs ↔
      ∃ v ∈ rs, v.event.election a lim cal formed cut = some x.pick ∧ v.span = x.span := by
  induction rs with
  | nil => simp [validRows,List.filterMap]
  | cons v vs ih =>
    have step : validRows a lim cal formed cut (v::vs) =
        match v.event.election a lim cal formed cut with
        | none => validRows a lim cal formed cut vs
        | some e => ⟨v.span,e⟩ :: validRows a lim cal formed cut vs := by
      unfold validRows
      rw [List.filterMap]
      cases v.event.election a lim cal formed cut <;> rfl
    rw [step]
    cases h : v.event.election a lim cal formed cut <;>
      simp only [List.mem_cons,ih,or_and_right,exists_or,exists_eq_left']
    all_goals cases x <;> simp [h,and_comm,eq_comm]

variable (rs : List (Row P)) (cut later : Nat)

theorem slice (le : cut ≤ later) (x : Entry a) :
    x ∈ validRows a lim cal formed cut rs ↔
      x ∈ validRows a lim cal formed later rs ∧ x.pick.day ≤ cut := by
  simp only [valid_iff,as_of a lim cal formed _ cut later le]
  constructor
  · rintro ⟨v,m,⟨h,d⟩,s⟩
    exact ⟨⟨v,m,h,s⟩,d⟩
  rintro ⟨⟨v,m,h,s⟩,d⟩
  exact ⟨v,m,⟨h,d⟩,s⟩

def candidates (day : Nat) := winners (validRows a lim cal formed day rs)

theorem persists (le : cut ≤ later) (seen : validRows a lim cal formed cut rs ≠ [])
    (x : Entry a) : x ∈ candidates a lim cal formed rs cut ↔ x ∈ candidates a lim cal formed rs later := by
  have atCut := slice a lim cal formed rs cut later le
  simp only [candidates,mem_winners,viable]
  constructor
  · rintro ⟨h,first⟩
    obtain ⟨l,u⟩ := (atCut x).mp h
    refine ⟨l,fun y m => ?_⟩
    by_cases inTime : y.pick.day ≤ cut
    · exact first y ((atCut y).mpr ⟨m,inTime⟩)
    exact .inl (by omega)
  rintro ⟨h,first⟩
  obtain ⟨z,hz,_⟩ := minimum _ seen (fun y => y.span.lo)
  obtain ⟨m,d⟩ := (atCut z).mp hz
  have b := first z m
  exact ⟨(atCut x).mpr ⟨h,by omega⟩,fun y w => first y ((atCut y).mp w).1⟩

end Obligations.Audit.BookSlot
