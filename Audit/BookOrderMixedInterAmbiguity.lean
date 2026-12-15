import Audit.BookOrderMixedInterScope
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

local notation "D" => points ns seen b xs

def reversal (r u : Relation) :=
  ∃ x ∈ D, ∃ y ∈ D, x.1 = y.1 ∧ x ≠ y ∧
    ((r (x,y) = true ∧ u (y,x) = true) ∨ (r (y,x) = true ∧ u (x,y) = true))

theorem sameTime {r u : Relation} (hr : chronological r) (hu : chronological u)
    {x y : Event} (left : r (x,y) = true) (right : u (y,x) = true) : x.1 = y.1 := by
  have a : ¬ x.1.before y.1 = true := fun h =>
    Bool.false_ne_true ((reverse hu.1 _ _ right).symm.trans (hu.2 (x,y) h))
  have c : ¬ y.1.before x.1 = true := fun h =>
    Bool.false_ne_true ((reverse hr.1 _ _ left).symm.trans (hr.2 (y,x) h))
  cases hx : x.1
  cases hy : y.1
  simp [hx,hy,Moment.before] at a c
  congr 1 <;> omega

theorem divergence {r u : Relation} (hr : chronological r) (hu : chronological u)
    (ok : A u) {ls : Lines P} {z : Setoff.Result P} (good : R r [] xs ls z)
    (bad : ¬ R u [] xs ls z) : reversal ns seen b xs r u := by
  apply Classical.byContradiction
  intro off
  apply bad
  apply transportAll ns seen b xs hu ok _ good
  intro x a y c
  by_cases eq : x = y
  · subst y; rw [hr.1.irrefl,hu.1.irrefl]
  rcases hr.1.total x y eq with l|l <;> rcases hu.1.total x y eq with m|m
  · exact l.trans m.symm
  · exact (off ⟨x,a,y,c,sameTime hr hu l m,eq,.inl ⟨l,m⟩⟩).elim
  · exact (off ⟨x,a,y,c,sameTime hu hr m l,eq,.inr ⟨l,m⟩⟩).elim
  exact (reverse hr.1 _ _ l).trans (reverse hu.1 _ _ m).symm

variable {C V E : Type} (cs : List C) (view : Lines P → Setoff.Result P → C → Except E V)
local notation "M" => model ns seen b xs ds policy vs edge rules cs view

theorem oneOrderSuffices (fixed : ∀ r u, F r → A r → F u → A u → ¬ reversal ns seen b xs r u)
    {r : Relation} (fit : F r) {ls : Lines P} {z : Setoff.Result P} (good : R r [] xs ls z)
    (read : ∀ c ∈ cs, ∃ v, view ls z c = .ok v) : JointlyRealizable M := by
  have live := allowed ns seen b xs good
  intro _ _
  refine ⟨(ls,z),⟨r,fit,good⟩,?_⟩
  rintro u _ v ⟨f,clock,eq⟩
  subst v
  refine ⟨(ls,z),?_,?_⟩
  · have hr := (eachSlice _ _ _ _ _ fit [] []).1
    have hu := (eachSlice _ _ _ _ _ f [] []).1
    exact Classical.byContradiction (fun bad => fixed r u fit live f clock
      (divergence ns seen b xs hr hu clock good bad))
  intro c m
  obtain ⟨value,k⟩ := read c m
  exact ⟨value,k,k⟩

theorem differentAnswers {r u : Relation} (hr : chronological r) (hu : chronological u)
    {ls qs : Lines P} {z w : Setoff.Result P} (l : R r [] xs ls z) (m : R u [] xs qs w)
    (c : C) (diff : view ls z c ≠ view qs w c) : reversal ns seen b xs r u := by
  apply divergence ns seen b xs hr hu (allowed ns seen b xs m) l
  intro h
  obtain ⟨rfl,rfl⟩ := uniqueRoute hu h m
  exact diff rfl

end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
