import Audit.BookOrderMixedInterHolderFormerJoint
import Audit.AssignedStages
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
namespace Against
abbrev Clock := Event → Moment

def rank (r : Relation) (x : Event) : List Event → Nat
  | [] => 0
  | y :: ys => (if y.1 = x.1 ∧ r (y,x) then 1 else 0) + rank r x ys

theorem bound (r : Relation) (x : Event) (es : List Event) : rank r x es ≤ es.length := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons y ys ih => rw [rank,List.length_cons]; split <;> omega

theorem increase {r : Relation} (hr : Linear r) (x y : Event) (eq : x.1 = y.1)
    (lt : r (x,y) = true) (es : List Event) :
    rank r x es ≤ rank r y es ∧ (x ∈ es → rank r x es < rank r y es) := by
  induction es with
  | nil => simp [rank]
  | cons z zs ih =>
    rw [rank,rank,List.mem_cons]
    by_cases h : x = z
    · subst z
      simp only [eq,lt,hr.irrefl]
      split <;> split <;> simp_all <;> omega
    by_cases a : z.1 = x.1 ∧ r (z,x) = true
    · rw [if_pos a,if_pos (show z.1 = y.1 ∧ r (z,y) = true from ⟨a.1.trans eq,hr.trans _ _ _ a.2 lt⟩)]
      simp only [h,false_or]
      exact ⟨by omega,fun m => by have k := ih.2 m; omega⟩
    rw [if_neg a]
    simp only [h,false_or]
    split <;> exact ⟨by omega,fun m => by have k := ih.2 m; omega⟩

def pad (es : List Event) (t : Moment) : Moment := ⟨t.day,t.withinDay * (es.length+1)⟩
def stamp (es : List Event) (r : Relation) (x : Event) : Moment :=
  if x ∈ es then ⟨x.1.day,(pad es x.1).withinDay + rank r x es + 1⟩ else pad es x.1

theorem precedes {r : Relation} (hr : chronological r) (es : List Event) (x y : Event)
    (hx : x ∈ es) (hy : y ∈ es) (lt : r (x,y) = true) :
    (stamp es r x).before (stamp es r y) = true := by
  have no : y.1.before x.1 ≠ true := fun h =>
    Bool.false_ne_true ((reverse hr.1 _ _ lt).symm.trans (hr.2 (y,x) h))
  simp [stamp,hx,hy,pad,Moment.before] at no ⊢
  by_cases e : x.1 = y.1
  · have g := (increase hr.1 x y e lt es).2 hx
    rw [e]; omega
  have n : x.1.day ≠ y.1.day ∨ x.1.withinDay ≠ y.1.withinDay := by
    obtain ⟨⟨a,b⟩,_⟩ := x
    obtain ⟨⟨c,d⟩,_⟩ := y
    simp at e ⊢
    omega
  by_cases d : x.1.day < y.1.day
  · exact Or.inl d
  have low : x.1.withinDay + 1 ≤ y.1.withinDay := by omega
  have k := Nat.mul_le_mul_right (es.length+1) low
  rw [Nat.add_mul,Nat.one_mul] at k
  have b := bound r x es
  omega

theorem reflects {r : Relation} (hr : chronological r) (es : List Event) (x y : Event)
    (hx : x ∈ es) (hy : y ∈ es) :
    (stamp es r x).before (stamp es r y) = r (x,y) := by
  by_cases e : x = y
  · subst y; simp [hr.1.irrefl,Moment.before]
  rcases hr.1.total x y e with h|h
  · exact (precedes hr es x y hx hy h).trans h.symm
  have p := precedes hr es y x hy hx h
  rw [reverse hr.1 _ _ h]
  simp [Moment.before] at p ⊢
  omega
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
