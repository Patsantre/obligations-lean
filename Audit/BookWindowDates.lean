import Audit.BookStrictWindow
namespace Obligations.Audit.BookWindow
open AssignedSetoff BookStrict
open Surety (Moment)
variable {P : Type} [DecidableEq P]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def le (a b : Moment) := b.before a = false
instance (a b : Moment) : Decidable (le a b) := by unfold le; infer_instance

def succ (t : Moment) : Moment := ⟨t.day,t.withinDay+1⟩

theorem trans (a b c : Moment) (h : le a b) (k : le b c) : le a c := by
  simp [le,Moment.before] at *
  omega

theorem total (a b : Moment) : le a b ∨ le b a := by
  simp [le,Moment.before]
  omega

theorem representative (lo t : Moment) (h : le lo t) (marks : List Moment) :
    ∃ r ∈ lo::marks, le lo r ∧ le r t ∧ ∀ m ∈ marks, le m t → le m r := by
  induction marks with
  | nil => exact ⟨lo,by simp,by simp [le,Moment.before],h,by simp⟩
  | cons m ms ih =>
    obtain ⟨r,mem,a,b,rest⟩ := ih
    by_cases pick : le m t ∧ le r m
    · refine ⟨m,by simp,trans _ _ _ a pick.2,pick.1,?_⟩
      intro k hk kt
      rcases List.mem_cons.mp hk with rfl | kx
      · simp [le,Moment.before]
      exact trans _ _ _ (rest k kx kt) pick.2
    · refine ⟨r,?_,a,b,?_⟩
      · simp at mem ⊢
        exact mem.imp_right Or.inr
      intro k hk kt
      rcases List.mem_cons.mp hk with rfl | kx
      · exact (total _ _).resolve_right (fun e => pick ⟨kt,e⟩)
      exact rest k kx kt

def marks : List Moment → List Moment
  | [] => []
  | q::qs => q :: succ q :: marks qs

def agrees (a b t : Moment) := a.before t = b.before t ∧ t.before a = t.before b

theorem stable (lo t : Moment) (h : le lo t) (events : List Moment) :
    ∃ r ∈ lo :: marks events, le lo r ∧ le r t ∧ ∀ m ∈ events, agrees r t m := by
  obtain ⟨r,m,l,u,all⟩ := representative lo t h (marks events)
  refine ⟨r,m,l,u,?_⟩
  intro q hq
  have mem : q ∈ marks events ∧ succ q ∈ marks events := by
    clear m all
    induction events with
    | nil => simp at hq
    | cons x xs ih =>
      rcases List.mem_cons.mp hq with rfl | inside
      · simp [marks]
      · simp [marks,(ih inside).1,(ih inside).2]
  have first := all q mem.1
  have next := all _ mem.2
  constructor <;> apply Bool.eq_iff_iff.mpr <;> simp [le,Moment.before,succ] at first next u ⊢ <;> omega
end Obligations.Audit.BookWindow
