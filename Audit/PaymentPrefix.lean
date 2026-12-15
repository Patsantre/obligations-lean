import Audit.VisiblePayments

namespace Obligations.Audit.PaymentPrefix
open ClaimTransfer VisiblePayments
open Surety (Moment)
variable {K E : Type}

def sorted : List (Entry K E) → Prop
  | [] => True
  | r :: rs => (∀ y ∈ rs, r.time.before y.time = true) ∧ sorted rs

theorem earlier (x y z : Moment) (h : x.before y = true) (e : y.before z = true) :
    x.before z = true := by
  simp [Moment.before] at *
  omega

theorem reverse (x y : Moment) (h : x.before y ≠ true) (ne : y ≠ x) : y.before x = true := by
  cases x; cases y
  simp [Moment.before] at *
  omega

theorem insert (r : Entry K E) (rs : List (Entry K E)) (ok : sorted rs)
    (fresh : ∀ y ∈ rs, y.time ≠ r.time) : sorted (insertRow r rs) := by
  induction rs with
  | nil => simp [insertRow,sorted]
  | cons x xs ih =>
    rw [sorted] at ok
    rw [insertRow]
    split
    · rename_i h
      rw [sorted,sorted]
      refine ⟨?_,ok⟩
      intro y m
      rcases List.mem_cons.mp m with rfl | m
      · exact h
      exact earlier _ _ _ h (ok.1 y m)
    · rename_i h
      rw [sorted]
      refine ⟨?_,ih ok.2 (fun y m => fresh y (.tail _ m))⟩
      intro y m
      rcases (inserted _ _ _).mp m with rfl | m
      · exact reverse _ _ h (fresh x (.head _))
      exact ok.1 _ m

theorem initial (xs ys : List (Entry K E)) (sx : sorted xs) (sy : sorted ys)
    (sub : ∀ x ∈ xs, x ∈ ys)
    (down : ∀ x ∈ xs, ∀ y ∈ ys, y.time.before x.time = true → y ∈ xs) :
    ∃ tail, ys = xs ++ tail := by
  induction xs generalizing ys with
  | nil => exact ⟨ys,rfl⟩
  | cons x xs ih =>
    have xm := sub x (.head _)
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [sorted] at sx sy
      have eq : x = y := by
        rcases List.mem_cons.mp xm with same | m
        · exact same
        have h := sy.1 x m
        rcases List.mem_cons.mp (down x (.head _) y (.head _) h) with same | a
        · exact same.symm
        have bad := earlier _ _ _ h (sx.1 y a)
        simp [Moment.before] at bad
      subst y
      have rest (z : Entry K E) (m : z ∈ xs) : z ∈ ys := by
        rcases List.mem_cons.mp (sub z (.tail _ m)) with rfl | a
        · have bad := sx.1 _ m
          simp [Moment.before] at bad
        exact a
      have lower (z : Entry K E) (m : z ∈ xs) (w : Entry K E) (n : w ∈ ys)
          (h : w.time.before z.time = true) : w ∈ xs := by
        rcases List.mem_cons.mp (down z (.tail _ m) w (.tail _ n) h) with rfl | a
        · have bad := sy.1 _ n
          simp [Moment.before] at bad
        exact a
      obtain ⟨tail,e⟩ := ih ys sx.2 sy.2 rest lower
      exact ⟨tail,by simp [e]⟩

theorem between (x y z : Moment) (h : x.before y = false) (e : x.before z = true) :
    y.before z = true := by
  simp [Moment.before] at *
  omega

theorem segment [DecidableEq K] [DecidableEq E] (right : K) (opening cut stamp : Moment)
    (rs xs ys : List (Entry K E)) (inc : Bool) (lt : cut.before stamp = true)
    (left : rowsThrough right opening cut rs inc = .ok xs)
    (rightRows : rowsThrough right opening stamp (rs.filter (fun r => r.time.before stamp)) inc = .ok ys) :
    ∃ tail, ys = xs ++ tail := by
  apply initial xs ys (preserves _ _ _ _ sorted trivial insert _ _ left)
    (preserves _ _ _ _ sorted trivial insert _ _ rightRows)
  · intro x m
    obtain ⟨inRows,eq,le,after⟩ := (VisiblePayments.exact _ _ _ _ _ _ left x).mp m
    have h := between _ _ _ le lt
    have rev : stamp.before x.time = false := by simp [Moment.before] at h ⊢; omega
    exact (VisiblePayments.exact _ _ _ _ _ _ rightRows x).mpr
      ⟨List.mem_filter.mpr ⟨inRows,h⟩,eq,rev,after⟩
  intro x m y n before
  have le := ((VisiblePayments.exact _ _ _ _ _ _ left x).mp m).2.2.1
  obtain ⟨inRows,eq,_,after⟩ := (VisiblePayments.exact _ _ _ _ _ _ rightRows y).mp n
  have rev : cut.before y.time = false := by simp [Moment.before] at le before ⊢; omega
  exact (VisiblePayments.exact _ _ _ _ _ _ left y).mpr
    ⟨(List.mem_filter.mp inRows).1,eq,rev,after⟩

end Obligations.Audit.PaymentPrefix
