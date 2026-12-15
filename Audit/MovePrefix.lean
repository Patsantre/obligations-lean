import Audit.MoveMembers

namespace Obligations.Audit.MovePrefix
open ClaimTransfer MoveHead MoveSchedule FileFlow MoveInventory MoveTrail MoveCount MoveMembers
open Surety (Moment)
variable {P I : Type} [DecidableEq P]
variable (c : Series String P I)

theorem identical (xs ys : List (Deal P)) (left : linear c xs) (right : linear c ys)
    (same : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (List.not_mem_nil y ((same y).mpr (.head _)))
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (List.not_mem_nil x ((same x).mp (.head _)))
    | cons y ys =>
      have eq : x = y := by
        by_cases e : x = y
        · exact e
        have m := (List.mem_cons.mp ((same x).mp (.head _))).resolve_left e
        have n := (List.mem_cons.mp ((same y).mpr (.head _))).resolve_left (Ne.symm e)
        exact False.elim ((left.1 y n).2 (right.1 x m).1)
      subst y
      refine congrArg (List.cons x) (ih ys left.2 right.2 ?_)
      intro z
      by_cases e : z = x
      · subst z
        have a : x ∉ xs := fun h => (left.1 x h).2 (left.1 x h).1
        have b : x ∉ ys := fun h => (right.1 x h).2 (right.1 x h).1
        simp [a,b]
      simpa [e] using same z

variable (t : Moment)
theorem suffix (xs ys : List (Deal P)) (left : linear c xs) (right : linear c ys)
    (same : ∀ x, x ∈ xs ↔ x ∈ ys ∧ t.before x.proposal.move.effective = false) :
    ∃ tail, ys = tail ++ xs ∧ ∀ x ∈ tail, t.before x.proposal.move.effective = true := by
  induction ys with
  | nil => exact ⟨[],(identical c xs [] left right (by simpa using same)).symm,by simp⟩
  | cons y ys ih =>
    cases test : t.before y.proposal.move.effective with
    | true =>
      have rest (x) : x ∈ xs ↔ x ∈ ys ∧ t.before x.proposal.move.effective = false := by
        by_cases e : x = y
        · simp [e,same,test]
        simpa [e] using same x
      obtain ⟨tail,eq,dates⟩ := ih right.2 rest
      refine ⟨y :: tail,by rw [eq]; rfl,?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl | m
      · exact test
      exact dates x m
    | false =>
      refine ⟨[],(identical c xs (y :: ys) left right ?_).symm,by simp⟩
      intro x
      rw [same]
      refine ⟨And.left,fun m => ⟨m,?_⟩⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact test
      rcases (right.1 x m).1 with lt | ⟨lt,_⟩
      · simp [Moment.before] at test lt ⊢; omega
      rw [lt,test]

theorem sequence (ps : List (Deal P)) (ok : c.movesThrough t = .ok ps)
    (late : t.before c.base.proposal.move.effective = false) : linear c ps.reverse := by
  obtain ⟨s,rs,out,run,rows,loop,size,rfl⟩ := decompose c t ps late ok
  obtain ⟨a,rfl,front,_⟩ := MoveCount.complete c t s rs out run rows loop size
  rw [List.reverse_reverse]
  exact front.trail.sequence

theorem extend (cut : Moment) (xs ys : List (Deal P))
    (late : t.before c.base.proposal.move.effective = false) (le : cut.before t = false)
    (short : c.movesThrough t = .ok xs) (long : c.movesThrough cut = .ok ys) :
    ∃ tail, ys = xs ++ tail ∧ ∀ x ∈ tail, t.before x.proposal.move.effective = true := by
  have full : cut.before c.base.proposal.move.effective = false := by
    simp [Moment.before] at late le ⊢; omega
  have same (x) : x ∈ xs.reverse ↔ x ∈ ys.reverse ∧ t.before x.proposal.move.effective = false := by
    rw [actual c t xs short late,actual c cut ys long full]
    by_cases e : x = initial c
    · subst x
      simp [initial,late]
    simp only [e,false_or,relevant]
    constructor
    · rintro ⟨m,k,v⟩
      exact ⟨⟨m,k,by simp [Moment.before] at v le ⊢; omega⟩,v⟩
    rintro ⟨⟨m,k,_⟩,v⟩
    exact ⟨m,k,v⟩
  obtain ⟨tail,eq,dates⟩ := suffix c t _ _ (sequence c t xs short late) (sequence c cut ys long full) same
  exact ⟨tail.reverse,by simpa [List.reverse_append] using congrArg List.reverse eq,
    fun x m => dates x (MoveDates.reverseMember m)⟩

theorem afterOpening (xs : List (Deal P)) (early : t.before c.base.proposal.move.effective = true)
    (sorted : linear c (xs ++ [initial c])) :
    ∀ x ∈ xs ++ [initial c], t.before x.proposal.move.effective = true := by
  induction xs with
  | nil => simp [initial,early]
  | cons x xs ih =>
    rw [List.cons_append] at sorted ⊢
    intro y m
    rcases List.mem_cons.mp m with rfl | m
    · have h := (sorted.1 (initial c) (List.mem_append_of_mem_right _ (.head _))).1
      rcases h with lt | ⟨eq,_⟩
      · exact PaymentPrefix.earlier _ _ _ early lt
      rw [← eq]; exact early
    exact ih sorted.2 y m

theorem anyTime (cut : Moment) (xs ys : List (Deal P)) (le : cut.before t = false)
    (short : c.movesThrough t = .ok xs) (long : c.movesThrough cut = .ok ys) :
    ∃ tail, ys = xs ++ tail ∧ ∀ x ∈ tail, t.before x.proposal.move.effective = true := by
  cases late : t.before c.base.proposal.move.effective with
  | false => exact extend c t cut xs ys late le short long
  | true =>
    have eq := shape c t xs short
    rw [if_pos late] at eq
    subst xs
    refine ⟨ys,rfl,?_⟩
    have form := shape c cut ys long
    cases full : cut.before c.base.proposal.move.effective with
    | true => rw [if_pos full] at form; simp [form]
    | false =>
      rw [if_neg (by simp [full])] at form
      obtain ⟨tail,rfl⟩ := form
      have line := sequence c cut _ long full
      rw [List.reverse_cons] at line
      intro x m
      have r : x ∈ (initial c :: tail).reverse.reverse := by rw [List.reverse_reverse]; exact m
      rw [List.reverse_cons] at r
      exact afterOpening c t tail.reverse late line x (MoveDates.reverseMember r)

end Obligations.Audit.MovePrefix
