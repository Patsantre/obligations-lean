import Audit.MoveTrail

namespace Obligations.Audit.MoveCount
open ClaimTransfer MoveHead MoveSchedule FileFlow MoveInventory MoveTrail
open Surety (Moment)

theorem removeOne {α : Type} (x : α) (ys : List α) (m : x ∈ ys) :
    ∃ zs : List α, ys.length = zs.length + 1 ∧ ∀ y, y ∈ ys ↔ y = x ∨ y ∈ zs := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨ys,rfl,fun _ => List.mem_cons⟩
    obtain ⟨zs,eq,mem⟩ := ih m
    exact ⟨y :: zs,by simp [eq],by simp [mem,or_left_comm]⟩

theorem cover {α : Type} (xs ys : List α) (single : once xs)
    (sub : ∀ x ∈ xs, x ∈ ys) (eq : xs.length = ys.length) : ∀ x ∈ ys, x ∈ xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons => contradiction
  | cons x xs ih =>
    obtain ⟨zs,size,m⟩ := removeOne x ys (sub x (.head _))
    have less (a) (h : a ∈ xs) : a ∈ zs := by
      rcases (m a).mp (sub a (.tail x h)) with rfl | n
      · exact False.elim (single.1 h)
      exact n
    have rest := ih zs single.2 less (by simp at eq; omega)
    intro a h
    rcases (m a).mp h with rfl | n
    · exact .head _
    exact .tail _ (rest a n)

theorem stored {α : Type} (xs : List (String × α)) (key : String) (x : α)
    (ok : xs.lookup key = some x) : x ∈ xs.map Prod.snd := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.lookup] at ok
    split at ok
    · cases ok; exact .head _
    exact .tail _ (ih ok)

theorem lastReverse {α : Type} (x : α) (xs : List α) : (x :: xs).reverse.getLast? = some x := by
  rw [List.reverse_cons]
  generalize xs.reverse = ys
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases ys with
    | nil => rfl
    | cons => exact ih

variable {P I : Type} [DecidableEq P]
variable (c : Series String P I) (t : Moment) (s : Data P)

theorem order (rs : List (Record P)) (timed : MoveDates.timed c s)
    (raw : ∀ r ∈ rs, r ∈ s.snd.fst) (sorted : PaymentPrefix.sorted rs) :
    ordered (rs.map Entry.event) := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    refine ⟨?_,ih (fun x m => raw x (.tail _ m)) sorted.2⟩
    intro x m
    obtain ⟨a,n,rfl⟩ := List.mem_map.mp m
    rw [← (timed r (raw r (.head _))).1,← (timed a (raw a (.tail _ n))).1]
    exact sorted.1 a n

theorem complete (rs : List (Record P)) (out : List (Deal P))
    (run : gather c t c.subsequent ⟨[],[],[]⟩ = .ok s)
    (rows : rowsThrough c.base.claim.id c.base.opening t s.snd.fst = .ok rs)
    (loop : List.forIn.loop (root s.fst) (initial c :: rs.map Entry.event) [] = .ok out)
    (size : out.length = s.snd.snd.length + 1) :
    ∃ a : Acc P, out = a.snd ∧ Front c s a ∧ ∀ x ∈ (roster c s).map Prod.snd, x ∈ out := by
  have valid := gatherValid c t _ _ _ (by simp [Valid]) run
  have timed := MoveDates.records c t _ _ _ (by simp [MoveDates.timed]) run
  have raw (r) (m : r ∈ rs) := ((VisiblePayments.exact _ _ _ _ _ _ rows r).mp m).1
  have sorted := VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ rows
  have sortedAll : ordered (initial c :: rs.map Entry.event) := by
    refine ⟨?_,order c s rs timed raw sorted⟩
    intro x m
    obtain ⟨r,n,rfl⟩ := List.mem_map.mp m
    obtain ⟨eq,lt⟩ := timed r (raw r n)
    rw [← eq]; exact lt
  have known : ∀ p ∈ initial c :: rs.map Entry.event, registered c s p ∧ parent c p.proposal.id = none := by
    intro p m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨initialRegistered c s,by simp [parent,initial]⟩
    obtain ⟨r,n,rfl⟩ := List.mem_map.mp m
    exact valid.2 r (raw r n)
  obtain ⟨a,rfl,front⟩ := roots c s valid _ [] out ⟨trivial,trivial,by simp,by simp⟩
    (by simp) sortedAll known (by simp) loop
  exact ⟨a,rfl,front,cover _ _ front.trail.single
    (fun p m => stored _ _ _ (front.trail.known p m)) (by simp [roster,size])⟩

end Obligations.Audit.MoveCount
