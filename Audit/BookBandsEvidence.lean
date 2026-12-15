import Audit.BookBandsUnion
namespace Obligations.Audit.BookBands
open Surety.Deadline

abbrev Evidence := deadlineImpl% Evidence
abbrev evidence := deadlineImpl% Evidence.mk
abbrev firm := deadlineImpl% Evidence.firm
abbrev possible := deadlineImpl% Evidence.possible
abbrev add := deadlineImpl% Evidence.add
abbrev intersections := deadlineImpl% intersections
abbrev atCut := deadlineImpl% Submission.atLiquidation

def bands (certain : Bool) (e : Evidence) := if certain then firm e else possible e
def accepts (certain : Bool) (w : Weight) :=
  w = .confirmed ∨ (certain = false ∧ w = .needsAssessment)

theorem add_exact (certain : Bool) (e : Evidence) (b : Band) (w : Weight) (i : Nat) :
    hit (bands certain (add e b w)) i ↔
      hit (bands certain e) i ∨ (inside b i ∧ accepts certain w) := by
  cases w with
  | none => simp only [accepts]; simp; rfl
  | confirmed =>
    have eq : bands certain (add e b .confirmed) = b :: bands certain e := by cases certain <;> rfl
    simp [eq,hit_cons,accepts,or_comm]
  | needsAssessment =>
    cases certain
    · change hit (b :: possible e) i ↔ _
      simp [hit_cons,accepts,bands,or_comm]
    · simp [accepts]; rfl

theorem hit_append (xs ys : List Band) (i : Nat) :
    hit (xs ++ ys) i ↔ hit xs i ∨ hit ys i := by
  induction xs with
  | nil => simp [hit]
  | cons a xs ih => simp only [List.cons_append,hit_cons,ih,or_assoc]

def cross (x y : Band) : Band := ⟨max x.first y.first,min x.past y.past⟩

theorem hit_map (x : Band) (ys : List Band) (i : Nat) :
    hit (ys.map (cross x)) i ↔ inside x i ∧ hit ys i := by
  simp only [hit,List.mem_map]
  constructor
  · rintro ⟨_,⟨b,h,rfl⟩,ok⟩
    simp only [inside,cross] at ok
    exact ⟨by unfold inside; omega,b,h,by unfold inside; omega⟩
  rintro ⟨ha,b,h,hb⟩
  refine ⟨_,⟨b,h,rfl⟩,?_⟩
  simp only [inside,cross] at *
  omega

theorem hit_intersections (xs ys : List Band) (i : Nat) :
    hit (intersections xs ys) i ↔ hit xs i ∧ hit ys i := by
  induction xs with
  | nil =>
    change hit [] i ↔ _
    simp [hit]
  | cons x xs ih =>
    change hit (ys.map (cross x) ++ intersections xs ys) i ↔ _
    rw [hit_append,hit_map,ih,hit_cons,or_and_right]

end Obligations.Audit.BookBands
