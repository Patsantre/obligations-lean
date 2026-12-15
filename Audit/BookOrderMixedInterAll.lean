import Audit.BookOrderMixedInterAmbiguity
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
variable (ns : Notices P) (seen : Moment) (b : Ledger P) (xs : Queue P)

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
local notation "K" => keyOf vs (reference ∘ vs)
local notation "T" => proposed ds policy

local notation "R" => Route ns seen b
local notation "A" => admitted ns seen b xs

variable {C V E : Type} (view : Lines P → Setoff.Result P → C → Except E V)

def settled :=
  ∃ r, F r ∧ ∃ ls z, R r [] xs ls z ∧
    ∀ u, F u → A u → ∃ ys w, R u [] xs ys w ∧
      ∀ c, ∃ v, view ls z c = .ok v ∧ view ys w c = .ok v

local notation "M" => model ns seen b xs ds policy vs edge rules
local notation "Goal" => settled ns seen b xs ds policy vs edge rules view

theorem singletons : Goal ↔ JointlyRealizable (M [] view) ∧
    ∀ c, JointlyRealizable (M [c] view) := by
  constructor
  · rintro ⟨r,m,ls,z,h,all⟩
    have any (cs : List C) : JointlyRealizable (M cs view) := by
      intro _ _
      refine ⟨(ls,z),⟨r,m,h⟩,?_⟩
      rintro u _ v ⟨f,a,eq⟩
      subst v
      obtain ⟨ys,w,route,each⟩ := all u f a
      exact ⟨(ys,w),route,fun c _ => each c⟩
    exact ⟨any [],fun c => any [c]⟩
  rintro ⟨zero,each⟩
  obtain ⟨⟨ls,z⟩,⟨r,m,h⟩,all⟩ := zero ⟨(),⟨0,0⟩,⟨0,0⟩,()⟩ trivial
  have hr := (eachSlice _ _ _ _ _ m [] []).1
  refine ⟨r,m,ls,z,h,?_⟩
  intro u f a
  obtain ⟨⟨ys,w⟩,k,_⟩ := all u () u ⟨f,a,rfl⟩
  have hu := (eachSlice _ _ _ _ _ f [] []).1
  refine ⟨ys,w,k,?_⟩
  intro c
  obtain ⟨x,_,sat⟩ := each c ⟨(),⟨0,0⟩,⟨0,0⟩,()⟩ trivial
  obtain ⟨⟨is',i⟩,l,v⟩ := sat r () r ⟨m,allowed ns seen b xs h,rfl⟩
  obtain ⟨⟨js',j⟩,g,q⟩ := sat u () u ⟨f,a,rfl⟩
  obtain ⟨rfl,rfl⟩ := uniqueRoute hr h l
  obtain ⟨rfl,rfl⟩ := uniqueRoute hu k g
  obtain ⟨x',l₁,l₂⟩ := v c (.head _)
  obtain ⟨y',g₁,g₂⟩ := q c (.head _)
  cases Except.ok.inj (l₁.symm.trans g₁)
  exact ⟨x',l₂,g₂⟩

theorem complete105 [DecidableEq V] (h : filed ds policy vs) :
    Goal ↔ ∀ (qs : List C), qs.length ≤ 1 → ∀ (ids : List I) (js : List J),
      ∃ (is' : List I) (js' : List J), (∀ i ∈ ids, i ∈ is') ∧ (∀ j ∈ js, j ∈ js') ∧
        robust ns seen b xs qs view a.journal rows vs edge rules is' js' = some true := by
  obtain ⟨is₀,js₀,ok⟩ := fixedSample105 ns seen b xs ds policy vs edge rules h
  rw [singletons]
  constructor
  · rintro ⟨zero,each⟩ qs len ids js
    refine ⟨is₀ ++ ids,js₀ ++ js,fun _ k => List.mem_append_of_mem_right _ k,
      fun _ k => List.mem_append_of_mem_right _ k,
      (ok _ _ (fun _ k => List.mem_append_of_mem_left _ k)
        (fun _ k => List.mem_append_of_mem_left _ k) qs view).mpr ?_⟩
    cases qs with
    | nil => exact zero
    | cons c tail =>
      cases tail with
      | nil => exact each c
      | cons => simp at len
  intro tests
  have small (qs : List C) (m : qs.length ≤ 1) : JointlyRealizable (M qs view) := by
    obtain ⟨is',js',hi,hj,good⟩ := tests qs m is₀ js₀
    exact (ok is' js' hi hj qs view).mp good
  exact ⟨small [] (by simp),fun c => small [c] (by simp)⟩

end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
