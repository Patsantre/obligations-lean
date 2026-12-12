import Audit.PortionPartitionConsistency
import Obligations.Delay

namespace Obligations.Audit.OpenPartsConsistency
open Delay
open Subsidiary (Portion)
open Surety (Moment)

private def count (u : Nat) (xs : List Portion) := (xs.filter (·.has u)).length
private def valid (xs : List Portion) := ∀ p ∈ xs, p.lo ≤ p.hi

@[simp] private theorem count_nil (u : Nat) : count u [] = 0 := rfl

private theorem count_cons (u : Nat) (q : Portion) (qs : List Portion) :
    count u (q :: qs) = (if q.has u then 1 else 0) + count u qs := by
  cases h : q.has u <;> simp [count,List.filter,h,Nat.add_comm]

private theorem count_join (u : Nat) (xs ys : List Portion) :
    count u (xs ++ ys) = count u xs + count u ys := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih => simp [count_cons,ih,Nat.add_assoc]

private theorem count_rev (u : Nat) (xs : List Portion) : count u xs.reverse = count u xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih => rw [List.reverse_cons,count_join,ih,count_cons,count_cons,count_nil]; omega

private theorem insert_count (u : Nat) (q : Portion) (xs : List Portion) :
    count u (orderedInsert (fun x y => x.lo < y.lo) q xs) = count u (q :: xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold orderedInsert
    split
    · rfl
    · simp [count_cons] at ih ⊢
      omega

private theorem insert_valid (q : Portion) (xs : List Portion) (ok : valid xs) (hq : q.lo ≤ q.hi) :
    valid (orderedInsert (fun x y => x.lo < y.lo) q xs) := by
  induction xs with
  | nil => simpa [orderedInsert,valid] using hq
  | cons y ys ih =>
    have hy := ok y (.head _)
    have tail : valid ys := fun x hx => ok x (.tail _ hx)
    unfold orderedInsert
    split
    · simpa [valid,hq,hy] using tail
    · simpa [valid,hy] using ih tail

private theorem merge_count (u : Nat) (xs acc : List Portion) (good : valid xs) (past : valid acc) :
    count u (mergeAdjacent xs acc) = count u xs + count u acc := by
  induction xs generalizing acc with
  | nil => simp [mergeAdjacent,count_rev]
  | cons q qs ih =>
    have hq := good q (.head _)
    have goodTail : valid qs := fun x hx => good x (.tail _ hx)
    cases acc with
    | nil =>
      rw [mergeAdjacent,ih _ goodTail (by simpa [valid] using hq)]
      simp [count_cons,Nat.add_comm]
    | cons h tail =>
      have hh := past h (.head _)
      cases abut : h.hi == q.lo with
      | false =>
        simp only [mergeAdjacent,abut,Bool.false_eq_true,if_false]
        rw [ih _ goodTail (by simpa [valid,hq] using past)]
        simp only [count_cons]; omega
      | true =>
        have eq := (beq_iff_eq _ _).mp abut
        have hnew : h.lo ≤ q.hi := by omega
        have tailGood : valid tail := fun x hx => past x (.tail _ hx)
        simp only [mergeAdjacent,abut,if_true]
        rw [ih _ goodTail (by simpa [valid,hnew] using tailGood)]
        simp only [count_cons,Portion.has]
        split <;> split <;> split <;> simp only [Bool.and_eq_true,decide_eq_true_eq] at * <;> omega

private theorem suffixes_bound (read : Portion → Except E Nat) (u : Nat) (xs acc live : List Portion)
    (bound : ∀ q n, read q = .ok n → n ≤ q.hi-q.lo) (good : valid acc)
    (run : liveSuffixes read xs acc = .ok live) :
    valid live ∧ count u live ≤ count u acc + count u xs := by
  induction xs generalizing acc with
  | nil => cases run; exact ⟨good,by simp [count]⟩
  | cons q qs ih =>
    cases h : read q with
    | error err => simp [liveSuffixes,h,bind,Except.bind] at run
    | ok n =>
      by_cases pos : 0 < n
      · simp [liveSuffixes,h,pos,bind,Except.bind] at run
        have val := insert_valid (⟨q.hi-n,q.hi⟩ : Portion) acc good (Nat.sub_le ..)
        obtain ⟨ok,le⟩ := ih _ val run
        refine ⟨ok,?_⟩
        rw [insert_count,count_cons] at le
        rw [count_cons]
        have cap := bound q n h
        simp only [Portion.has] at le ⊢
        split at le <;> split <;> simp only [Bool.and_eq_true,decide_eq_true_eq] at * <;> omega
      · simp [liveSuffixes,h,pos,bind,Except.bind] at run
        obtain ⟨ok,le⟩ := ih _ good run
        exact ⟨ok,by rw [count_cons]; omega⟩

private def survives (read : Portion → Except E Nat) (u : Nat) (xs : List Portion) :=
  ∃ q ∈ xs, ∃ n, read q = .ok n ∧ q.hi - n ≤ u ∧ u < q.hi

private theorem survives_cons (read : Portion → Except E Nat) (u : Nat) (q : Portion) (qs : List Portion)
    (n : Nat) (readAt : read q = .ok n) :
    survives read u (q :: qs) ↔ (q.hi - n ≤ u ∧ u < q.hi) ∨ survives read u qs := by
  constructor
  · intro ⟨x,mem,m,ok,lower,upper⟩
    rcases List.mem_cons.mp mem with rfl | tail
    · cases Except.ok.inj (readAt.symm.trans ok)
      exact .inl ⟨lower,upper⟩
    · exact .inr ⟨x,tail,m,ok,lower,upper⟩
  · rintro (⟨lower,upper⟩ | ⟨x,h,m,ok,lower,upper⟩)
    · exact ⟨q,.head _,n,readAt,lower,upper⟩
    · exact ⟨x,.tail _ h,m,ok,lower,upper⟩

private theorem live_members (read : Portion → Except E Nat) (u : Nat) (xs acc live : List Portion)
    (run : liveSuffixes read xs acc = .ok live) :
    0 < count u live ↔ 0 < count u acc ∨ survives read u xs := by
  induction xs generalizing acc with
  | nil => cases run; simp [survives]
  | cons q qs ih =>
    cases h : read q with
    | error err => simp [liveSuffixes,h,bind,Except.bind] at run
    | ok n =>
      rw [survives_cons _ _ _ _ _ h]
      by_cases pos : 0 < n
      · simp [liveSuffixes,h,pos,bind,Except.bind] at run
        rw [ih _ run,insert_count,count_cons]
        simp only [Portion.has,Bool.and_eq_true,decide_eq_true_eq]
        by_cases hit : q.hi - n ≤ u ∧ u < q.hi
        · simp [hit,show 0 < 1 + count u acc by omega]
        · simp [hit]
      · simp [liveSuffixes,h,pos,bind,Except.bind] at run
        rw [ih _ run]
        have miss : ¬ (q.hi - n ≤ u ∧ u < q.hi) := by omega
        simp [miss]

def subdivision [DecidableEq K] [DecidableEq P] (c : Case K P) (p : Portion) (cut : Moment)
    (side : Side) := p.pieces
  ((c.ends.filter (fun e => e.ref == c.schedule.ref && side.reached cut e.when)).map (·.part) ++
    c.interruptions.map (·.part)) (fun _ => true)

private theorem position_bound [DecidableEq K] [DecidableEq P] (c : Case K P) (q : Portion)
    (cut seen : Moment) (side : Side) (restorable : Bool) (v : Position)
    (run : c.position q cut seen side restorable = .ok v) : v.outstanding ≤ q.hi-q.lo := by
  cases h : c.boundedPosition q cut seen side restorable with
  | error err => simp [Case.position,h,Except.map] at run
  | ok val => simp [Case.position,h,Except.map] at run; exact run ▸ val.property

theorem open_parts_exact [DecidableEq K] [DecidableEq P] (c : Case K P) (p : Portion)
    (cut seen : Moment) (side : Side) (restorable : Bool) (out : List Portion)
    (run : c.openParts p cut seen side restorable = .ok out) (u : Nat) :
    (out.filter (·.has u)).length ≤ 1 ∧
    (0 < (out.filter (·.has u)).length ↔ ∃ q ∈ subdivision c p cut side, ∃ v,
      c.position q cut seen side restorable = .ok v ∧ q.hi-v.outstanding ≤ u ∧ u < q.hi) := by
  let read := fun q => (c.position q cut seen side restorable).map Position.outstanding
  let xs := subdivision c p cut side
  have bound (q : Portion) (n : Nat) (ok : read q = .ok n) : n ≤ q.hi-q.lo := by
    cases checked : c.position q cut seen side restorable with
    | error err => simp [read,checked,Except.map] at ok
    | ok v =>
      simp [read,checked,Except.map] at ok
      exact ok ▸ position_bound _ _ _ _ _ _ _ checked
  change (do
    let _ ← c.position p cut seen side restorable
    let live ← liveSuffixes read xs []
    pure (mergeAdjacent live [])) = .ok out at run
  cases h : c.position p cut seen side restorable with
  | error err => simp [h,bind,Except.bind] at run
  | ok v =>
    cases calcLive : liveSuffixes read xs [] with
    | error err => simp [h,calcLive,bind,Except.bind] at run
    | ok live =>
      simp [h,calcLive,bind,Except.bind,pure,Except.pure] at run
      subst out
      have empty : valid [] := by simp [valid]
      obtain ⟨well,le⟩ := suffixes_bound read u xs [] live bound empty calcLive
      have cap : count u xs ≤ 1 := PortionPartitionConsistency.one_piece_per_unit p _ _ u
      change count u (mergeAdjacent live []) ≤ 1 ∧ (0 < count u (mergeAdjacent live []) ↔ _)
      rw [merge_count u live [] well empty,count_nil,Nat.add_zero]
      constructor
      · simp only [count_nil,Nat.zero_add] at le
        exact Nat.le_trans le cap
      · rw [live_members read u xs [] live calcLive,count_nil]
        simp only [Nat.lt_irrefl,false_or]
        constructor
        · intro ⟨q,mem,n,yes,lo,hi⟩
          cases hv : c.position q cut seen side restorable with
          | error err => simp [read,hv,Except.map] at yes
          | ok w =>
            simp [read,hv,Except.map] at yes
            exact ⟨q,mem,w,hv,yes ▸ lo,hi⟩
        · intro ⟨q,mem,w,yes,lo,hi⟩
          exact ⟨q,mem,w.outstanding,by simp [read,yes,Except.map],lo,hi⟩

private theorem same_piece (xs : List Portion) (u : Nat) (cap : count u xs ≤ 1) (p q : Portion)
    (pm : p ∈ xs) (qm : q ∈ xs) (pin : p.has u = true) (qin : q.has u = true) : p = q := by
  have left : p ∈ xs.filter (·.has u) := List.mem_filter.mpr ⟨pm,pin⟩
  have right : q ∈ xs.filter (·.has u) := List.mem_filter.mpr ⟨qm,qin⟩
  generalize hs : xs.filter (·.has u) = filtered at left right
  change (xs.filter (·.has u)).length ≤ 1 at cap
  rw [hs] at cap
  cases filtered with
  | nil => cases left
  | cons h t =>
    cases t with
    | nil => simp at left right; exact left.trans right.symm
    | cons h' t' => simp at cap

theorem unit_in_open_part [DecidableEq K] [DecidableEq P] (c : Case K P) (p q : Portion)
    (cut seen : Moment) (side : Side) (restorable : Bool) (out : List Portion) (v : Position) (u : Nat)
    (read : c.openParts p cut seen side restorable = .ok out)
    (piece : q ∈ subdivision c p cut side) (contains : q.has u = true)
    (balance : c.position q cut seen side restorable = .ok v) :
    0 < (out.filter (·.has u)).length ↔ q.hi-v.outstanding ≤ u := by
  have exactParts := (open_parts_exact c p cut seen side restorable out read u).2
  have cap : count u (subdivision c p cut side) ≤ 1 := PortionPartitionConsistency.one_piece_per_unit p _ _ u
  constructor
  · intro found
    obtain ⟨other,mem,w,yes,lo,hi⟩ := exactParts.mp found
    have size := position_bound _ _ _ _ _ _ _ yes
    have inside : other.has u = true := by simp [Portion.has,hi]; omega
    cases same_piece _ u cap q other piece mem contains inside
    cases Except.ok.inj (yes.symm.trans balance)
    exact lo
  · intro lo
    exact exactParts.mpr ⟨q,piece,v,balance,lo,(by simpa [Portion.has] using contains : q.lo ≤ u ∧ u < q.hi).2⟩

theorem closed_piece_excluded [DecidableEq K] [DecidableEq P] (c : Case K P) (p q : Portion)
    (cut seen : Moment) (side : Side) (restorable : Bool) (out : List Portion) (v : Position) (u : Nat)
    (read : c.openParts p cut seen side restorable = .ok out)
    (piece : q ∈ subdivision c p cut side) (contains : q.has u = true)
    (balance : c.position q cut seen side restorable = .ok v) (closed : v.outstanding = 0) :
    (out.filter (·.has u)).length = 0 := by
  have membership := unit_in_open_part c p q cut seen side restorable out v u read piece contains balance
  rw [closed,Nat.sub_zero] at membership
  have upper : u < q.hi := (by simpa [Portion.has] using contains : q.lo ≤ u ∧ u < q.hi).2
  omega

/-- Любая часть, целиком покрытая установленными прекращениями этого
требования, имеет нулевой остаток в публичном расчёте. -/
theorem confirmed_cover_zero [DecidableEq K] [DecidableEq P] (c : Case K P) (q : Portion)
    (cut seen : Moment) (side : Side) (restorable : Bool) (v : Position)
    (balance : c.position q cut seen side restorable = .ok v)
    (cover : ∀ u, q.lo ≤ u → u < q.hi →
      ∃ e ∈ c.ends, c.confirmedAt cut seen side e ∧ e.part.has u = true) : v.outstanding = 0 := by
  cases h : c.accountedPosition q cut seen side restorable with
  | error err => simp [Case.position,Case.boundedPosition,h,Except.map] at balance
  | ok checked =>
    simp [Case.position,Case.boundedPosition,h,Except.map] at balance
    subst v
    obtain ⟨stock,ended,lo,hi,amount,kept⟩ := checked.property.2
    rw [amount]
    apply PortionPartitionConsistency.full_cover_zero_remaining
    intro u low high
    obtain ⟨e,mem,yes,inside⟩ := cover u (by omega) (by omega)
    exact List.any_eq_true.mpr ⟨e.part,kept e mem yes,inside⟩

/-- На любом участке запроса ранее погашенная единица не попадает
в открытый остаток, включая частичное пересечение двух участков. -/
theorem confirmed_unit_excluded [DecidableEq K] [DecidableEq P] (c : Case K P) (p : Portion)
    (cut seen : Moment) (side : Side) (restorable : Bool) (out : List Portion) (u : Nat)
    (read : c.openParts p cut seen side restorable = .ok out)
    (e : EndOfPerformance K P) (mem : e ∈ c.ends) (yes : c.confirmedAt cut seen side e)
    (inside : e.part.has u = true) : (out.filter (·.has u)).length = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro positive
  obtain ⟨q,piece,v,bal,lower,upper⟩ := (open_parts_exact c p cut seen side restorable out read u).2.mp positive
  have cap := position_bound _ _ _ _ _ _ _ bal
  have contains : q.has u = true := by simp [Portion.has,upper]; omega
  have matchEnd : e ∈ c.ends.filter (fun x => x.ref == c.schedule.ref && side.reached cut x.when) :=
    List.mem_filter.mpr ⟨mem,by simp [yes.1,yes.2.1]⟩
  have bounds := PortionPartitionConsistency.piece_inside_cut p q e.part _ _ piece
    (List.mem_append_of_mem_left _ (List.mem_map.mpr ⟨e,matchEnd,rfl⟩)) u ⟨contains,inside⟩
  have closed := confirmed_cover_zero c q cut seen side restorable v bal (by
    intro n lo hi
    exact ⟨e,mem,yes,by simp [Portion.has]; omega⟩)
  omega

end Obligations.Audit.OpenPartsConsistency
