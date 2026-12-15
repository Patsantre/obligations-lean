import Audit.PaymentCreditRead
namespace Obligations.Audit.PaymentCreditTotal
open PaymentCreditWindow PaymentCreditRead Delay Discharge
open Surety (Moment)
private def hits (f : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if f x then 1 else 0) + hits f xs

private theorem hits_append (f : α → Bool) (xs ys : List α) :
    hits f (xs ++ ys) = hits f xs + hits f ys := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih => simp [hits,ih,Nat.add_assoc]

private theorem hits_reverse (f : α → Bool) (xs : List α) : hits f xs.reverse = hits f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.reverse_cons,hits_append,hits,ih,Nat.add_comm]

private theorem zero_hits (x : Moment) (xs : List Moment) (notSeen : xs.elem x = false) :
    hits (· == x) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x = y
    · simp [List.elem,h] at notSeen
    · simp [List.elem,h] at notSeen
      have neg := (beq_eq_false_iff_ne x y).mpr h
      simp [neg] at notSeen
      simp [hits,Ne.symm h,ih notSeen]

private theorem unique_points (xs : List Moment) (x : Moment) : hits (· == x) xs.eraseDups ≤ 1 := by
  have loop (rest acc : List Moment) (bound : hits (· == x) acc ≤ 1) :
      hits (· == x) (List.eraseDups.loop rest acc) ≤ 1 := by
    induction rest generalizing acc with
    | nil => simpa [List.eraseDups.loop,hits_reverse] using bound
    | cons y ys ih =>
      cases seen : acc.elem y <;> simp only [List.eraseDups.loop,seen]
      · apply ih
        by_cases h : y = x
        · subst y
          simp [hits,zero_hits x acc seen]
        · simpa [hits,h] using bound
      · exact ih acc bound
  exact loop xs [] (by simp [hits])

variable {P : Type} [DecidableEq P]
variable (h : Case String P) (cut seen : Moment)

def count (t : Moment) (xs : List Entry) := hits (fun e => e.when == t) xs

def total (t : Moment) : List Entry → Nat
  | [] => 0
  | x :: xs => (if x.when = t then x.amount else 0) + total t xs

theorem once (ts : List Moment) (acc : List Entry) (t : Moment) :
    count t (ts.foldl (post h h.whole cut seen) acc) ≤ count t acc + hits (· == t) ts := by
  induction ts generalizing acc with
  | nil => simp [hits]
  | cons u us ih =>
    rw [List.foldl_cons,hits]
    refine Nat.le_trans (ih _) ?_
    unfold post
    split
    · omega
    dsimp only
    split
    · simp only [count,hits]
      omega
    omega

theorem single (t : Moment) (rows : List Entry) (one : count t rows ≤ 1) :
    total t rows = value t rows ∧ (count t rows = 0 → total t rows = 0) := by
  induction rows with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons e es ih =>
    by_cases eq : e.when = t
    · simp [count,hits,eq] at one
      have empty : count t es = 0 := by unfold count; omega
      simp [total,value,eq,(ih (by omega)).2 empty,count,hits]
      omega
    · simp [count,hits,eq] at one
      simpa [total,value,eq,count,hits] using ih one

theorem observed (b : Book String P) (k : Target String P) (d : Duty String P) (rows : List Entry)
    (found : b.findDuty k = .ok d) (hist : b.history k cut seen = .ok h)
    (plain : ConfirmedCoverage.Plain d.case cut) (clock : seen.before cut = false)
    (run : b.performanceCredits k .whole cut seen = .ok rows) (t : Moment) :
    count t rows ≤ 1 ∧ total t rows = value t rows := by
  have frame := (b.history_preserves_facts k d cut seen h found hist).2
  have size : h.schedule.units = d.case.schedule.units := by rw [frame]
  have range : d.range .whole = .ok h.whole := by simp [Duty.range,Case.whole,size]
  have valid : PaymentCreditWindow.valid h h.whole cut seen := by
    refine ⟨?_,?_,?_,?_,clock,Nat.zero_le _,Nat.le_refl _⟩
    · rw [frame]; exact plain.1
    · rw [frame]; exact plain.2.1
    · rw [frame]; exact plain.2.2.1
    · rw [frame]
  have bound : count t rows ≤ 1 := by
    rw [PaymentJournal.exact h h.whole cut seen b k .whole d rows found range hist valid run]
    have cap := once h cut seen (times h) [] t
    rw [show count t [] = 0 from rfl,Nat.zero_add] at cap
    exact Nat.le_trans cap (unique_points _ t)
  exact ⟨bound,(single t rows bound).1⟩

end Obligations.Audit.PaymentCreditTotal
