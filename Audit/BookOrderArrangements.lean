import Audit.BookOrderMandate
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline

namespace Portfolio

def insertions (x : I) : List I → List (List I)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertions x ys).map (fun zs => y :: zs)

inductive Insert (x : I) : List I → List I → Prop
  | here (xs) : Insert x xs (x :: xs)
  | next (y) {xs ys} : Insert x xs ys → Insert x (y :: xs) (y :: ys)

theorem insert_exact (x : I) (xs ys : List I) :
    ys ∈ insertions x xs ↔ Insert x xs ys := by
  constructor
  · induction xs generalizing ys with
    | nil =>
      simp [insertions]
      rintro rfl
      exact .here _
    | cons y xs ih =>
      rw [insertions,List.mem_cons,List.mem_map]
      rintro (rfl|⟨zs,h,rfl⟩)
      · exact .here _
      exact .next y (ih _ h)
  intro h
  induction h with
  | here xs => cases xs <;> exact .head _
  | next y _ ih => exact List.Mem.tail _ (List.mem_map_of_mem _ ih)

def arrangements : List I → List (List I)
  | [] => [[]]
  | x :: xs => (arrangements xs).bind (insertions x)

inductive Reorder : List I → List I → Prop
  | nil : Reorder [] []
  | cons {x xs ys zs} : Reorder xs ys → Insert x ys zs → Reorder (x :: xs) zs

theorem arrangements_exact (xs ys : List I) :
    ys ∈ arrangements xs ↔ Reorder xs ys := by
  constructor
  · induction xs generalizing ys with
    | nil =>
      simp [arrangements]
      rintro rfl
      exact .nil
    | cons x xs ih =>
      intro h
      obtain ⟨zs,m,k⟩ := (Composition.member_bind ..).mp h
      exact .cons (ih _ m) ((insert_exact ..).mp k)
  intro h
  induction h with
  | nil => exact .head _
  | cons _ ins ih => exact (Composition.member_bind ..).mpr ⟨_,ih,(insert_exact ..).mpr ins⟩

def unique (vs : I → Input P) : List I → List I
  | [] => []
  | x :: xs => if reference (vs x) ∈ xs.map (reference ∘ vs) then unique vs xs
               else x :: unique vs xs

end Portfolio
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
