import Audit.BookClaimMutualTie
import Audit.BookOrderArrangements
namespace Obligations.Audit.BookClaimMutualOrder
open BookFill.Sales.Timed.OrderAudit.Timeline.Portfolio
variable {α : Type} {x y : α} {xs ys zs : List α}

theorem self (xs : List α) : Reorder xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ih (.here _)

theorem commute (a : Insert x xs ys) (b : Insert y ys zs) :
    ∃ ws, Insert y xs ws ∧ Insert x ws zs := by
  induction a generalizing zs with
  | here xs =>
    cases b with
    | here => exact ⟨_,.here _,.next _ (.here _)⟩
    | next _ h => exact ⟨_,h,.here _⟩
  | next z a ih =>
    cases b with
    | here => exact ⟨_,.here _,.next _ (.next _ a)⟩
    | next _ h =>
      obtain ⟨_,i,j⟩ := ih h
      exact ⟨_,.next _ i,.next _ j⟩

theorem extract (a : Insert x xs ys) (b : Reorder ys zs) :
    ∃ ws, Reorder xs ws ∧ Insert x ws zs := by
  induction a generalizing zs with
  | here xs => cases b with | cons h i => exact ⟨_,h,i⟩
  | next z _a ih =>
    cases b with
    | cons h i =>
      obtain ⟨_,r,j⟩ := ih h
      obtain ⟨_,v,w⟩ := commute j i
      exact ⟨_,.cons r v,w⟩

theorem trans (a : Reorder xs ys) (b : Reorder ys zs) : Reorder xs zs := by
  induction a generalizing zs with
  | nil => exact b
  | cons _ i ih =>
    obtain ⟨_,r,j⟩ := extract i b
    exact .cons (ih r) j

theorem front (a : Insert x xs ys) : Reorder ys (x :: xs) := by
  induction a with
  | here xs => exact self _
  | next z _h ih => exact .cons ih (.next _ (.here _))

theorem symm (a : Reorder xs ys) : Reorder ys xs := by
  induction a with
  | nil => exact .nil
  | cons _ i ih => exact trans (front i) (.cons ih (.here _))

variable {β : Type} [DecidableEq β]

def review (read : List α → β) (xs : List α) : Option β :=
  let candidate := read xs
  if (arrangements xs).all (fun ys => decide (read ys = candidate)) then some candidate else none

theorem exactAnswer (read : List α → β) (xs : List α) (v : β) :
    review read xs = some v ↔ ∀ ys, Reorder xs ys → read ys = v := by
  unfold review
  dsimp only
  split <;> rename_i test <;> simp only [List.all_eq_true,decide_eq_true_eq,arrangements_exact] at test
  · have agree := test
    exact ⟨fun h ys r => (agree ys r).trans (Option.some.inj h),
      fun h => congrArg some (h xs (self xs))⟩
  · have conflict := test
    exact ⟨fun h => by contradiction,fun h => False.elim
      (conflict (fun ys r => (h ys r).trans (h xs (self xs)).symm))⟩

theorem invariant (read : List α → β) (a : Reorder xs ys) :
    review read xs = review read ys := by
  have eq (v : β) : review read xs = some v ↔ review read ys = some v := by
    rw [exactAnswer,exactAnswer]
    exact ⟨fun h zs r => h zs (trans a r),fun h zs r => h zs (trans (symm a) r)⟩
  cases x : review read xs with
  | some v => exact ((eq v).mp x).symm
  | none =>
    cases y : review read ys with
    | none => rfl
    | some v => exact x.symm.trans ((eq v).mpr y)

theorem splitDecision (read : List α → β) (a : Reorder xs ys) (diff : read xs ≠ read ys) :
    review read xs = none := by
  cases e : review read xs with
  | none => rfl
  | some v =>
    have all := (exactAnswer ..).mp e
    exact False.elim (diff ((all _ (self xs)).trans (all ys a).symm))

end Obligations.Audit.BookClaimMutualOrder
