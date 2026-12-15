import Audit.BookStartFamily
namespace Obligations.Audit.BookStart
open ChoiceOfPerformance FacultativeTiming Consistency Composition

open BookSlot (Span)

structure Evidence where
  formed : Nat
  due : Nat
  start : Span
  credit : Span
  valid : formed ≤ due
  fromFormation : formed ≤ start.lo
  feasible : start.lo ≤ credit.hi

variable (e : Evidence) (r : Policy) (day : Nat)

def fits (c : Course) :=
  c.formed = e.formed ∧ c.due = e.due ∧
  ∃ b k, c.start = some b ∧ c.credit = some k ∧ e.start.lo ≤ b ∧
    b ≤ e.start.hi ∧ e.credit.lo ≤ k ∧ k ≤ e.credit.hi

def atDates (b k : Nat) (l : e.formed ≤ b) (h : b ≤ k) : Course :=
  ⟨e.formed,e.due,some b,some k,e.valid,by simpa using l,by simpa using h⟩

def earliest := atDates e e.start.lo (max e.start.lo e.credit.lo)
  e.fromFormation (Nat.le_max_left ..)

def latest := atDates e (min e.start.hi e.credit.hi) e.credit.hi
  (by have := e.fromFormation; have := e.feasible; have := e.start.ordered; omega) (Nat.min_le_right ..)

theorem endpoints : fits e (earliest e) ∧ fits e (latest e) := by
  have := e.start.ordered
  have := e.credit.ordered
  have := e.feasible
  simp [fits,earliest,latest,atDates]
  omega

def threshold := if r = .byDeadline then min e.due day else day

theorem bounds (c : Course) (h : fits e c) (late : e.due < day) :
    (state c r day = .claimMain ↔ ∃ b, c.start = some b ∧ threshold e r day < b) ∧
    (state c r day = .discharged ↔ ∃ b k, c.start = some b ∧ c.credit = some k ∧
       b ≤ threshold e r day ∧ k ≤ day) ∧
    state c r day ≠ .waiting := by
  obtain ⟨_,u,b,k,v,w,_⟩ := h
  have lt : c.due < day := by omega
  refine ⟨?_,?_,by cases b : begun c r day <;> cases f : finished c r day <;> simp [state,b,f,lt]⟩
  · rw [claim_iff,← Bool.not_eq_true,started]
    cases r <;> simp [threshold,v,u] <;> omega
  rw [discharge_iff,closed]
  obtain ⟨j,l,m⟩ := c.validCredit k w
  have eq := Option.some.inj (v.symm.trans l)
  cases r <;> simp [threshold,v,w,u] <;> omega

theorem unanimous (late : e.due < day) (o : State) :
    (∀ c, fits e c → state c r day = o) ↔
      state (earliest e) r day = o ∧ state (latest e) r day = o := by
  constructor
  · intro h
    exact ⟨h _ (endpoints e).1,h _ (endpoints e).2⟩
  rintro ⟨a,z⟩ c h
  have p := bounds e r day _ (endpoints e).1 late
  have q := bounds e r day _ (endpoints e).2 late
  have u := bounds e r day _ h late
  obtain ⟨_,_,b,k,v,w,m,n,l,t⟩ := h
  obtain ⟨j,g,le⟩ := c.validCredit _ w
  have eq := Option.some.inj (v.symm.trans g)
  rw [a] at p
  rw [z] at q
  generalize state c r day = y at u ⊢
  simp only [earliest,latest,atDates,v,w,Option.some.injEq,exists_eq_left'] at p q u
  cases o <;> cases y <;> simp at p q u ⊢ <;> omega

end Obligations.Audit.BookStart
