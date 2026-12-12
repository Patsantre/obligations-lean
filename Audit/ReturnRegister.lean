import Audit.ReturnCapacity

namespace Obligations.Audit.ReturnRegister
open IndependentGuarantee.Variation DatedObservations ReturnCapacity
variable {K : Type} [DecidableEq K]

def put (r : Row K) : List (Row K) → List (Row K)
  | [] => [r]
  | s :: ss => if s.atTime.before r.atTime then s :: put r ss else r :: s :: ss

theorem mem_put (r s : Row K) (rs : List (Row K)) :
    s ∈ put r rs ↔ s = r ∨ s ∈ rs := by
  induction rs with
  | nil => simp [put]
  | cons x xs ih =>
    rw [put]
    split <;> simp [ih,or_left_comm]

theorem ordered_put (r : Row K) (rs : List (Row K)) (h : Ordered rs) : Ordered (put r rs) := by
  induction rs with
  | nil => simp [put,Ordered]
  | cons s ss ih =>
    rw [put]
    split
    · rename_i e
      refine ⟨?_,ih h.2⟩
      intro x m
      rcases (mem_put ..).mp m with rfl | m
      · simp [Surety.Moment.before] at e ⊢; omega
      exact h.1 _ m
    · rename_i e
      have le := Bool.eq_false_iff.mpr e
      refine ⟨?_,h⟩
      intro x m
      rcases List.mem_cons.mp m with rfl | m
      · exact le
      exact le_trans le (h.1 _ m)

def free : List (Row K) → List (Row K)
  | [] => []
  | r :: rs => if r.demand.isSome then free rs else put r (free rs)

theorem ordered (cs : List (Row K)) : Ordered (free cs) := by
  induction cs with
  | nil => trivial
  | cons r rs ih => rw [free]; split <;> first | exact ih | exact ordered_put _ _ ih

theorem put_total (v : Row K → Nat) (r : Row K) (rs : List (Row K)) :
    sum v (put r rs) = v r + sum v rs := by
  induction rs with
  | nil => rfl
  | cons s ss ih =>
    rw [put]
    split
    · rw [sum,ih,sum]; omega
    · rfl

/-- Выбор индикатора любой записи в качестве v проверяет её кратность. -/
theorem free_total (v : Row K → Nat) (cs : List (Row K)) :
    sum v (free cs) = sum (fun r => if r.demand.isSome then 0 else v r) cs := by
  induction cs with
  | nil => rfl
  | cons r rs ih =>
    cases h : r.demand.isSome <;> simp only [free,h,if_true,Bool.false_eq_true,
      if_false,sum,put_total,ih,Nat.zero_add]

def keys : List K → List K
  | [] => []
  | i :: is => if i ∈ keys is then keys is else i :: keys is

theorem nodup (xs : List K) : distinct (keys xs) := by
  induction xs with
  | nil => trivial
  | cons i is ih =>
    rw [keys]
    split
    · exact ih
    · exact ⟨by assumption,ih⟩

theorem mem_keys (k : K) (xs : List K) : k ∈ keys xs ↔ k ∈ xs := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    rw [keys]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun e => e.elim (fun eq => ih.mp (eq.symm ▸ h)) id⟩
    · simp [ih]

variable (ls : List (RecoveryLine K)) (cs : List (Row K))

def ids := keys (ls.map RecoveryLine.demand ++ cs.filterMap Reimbursement.demand)

def tally {α : Type} (date : α → Moment) (value : α → Nat) (xs : List α) (t : Moment) :=
  xs.foldr (fun x n => if t.before (date x) then n else value x + n) 0

theorem same {α : Type} (date : α → Moment) (v : α → Nat) (xs : List α) (a b : Moment)
    (h : ∀ d ∈ xs.map date, a.before d = b.before d) :
    tally date v xs a = tally date v xs b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e := ih (fun d m => h d (.tail _ m))
    simp only [tally,List.foldr,h _ (.head _)] at e ⊢
    rw [e]

def gross (t : Moment) (k : K) := tally RecoveryLine.atTime
  (fun r => if r.demand = k then r.reimbursable else 0) ls t
def direct (t : Moment) (k : K) := tally Reimbursement.atTime
  (fun r => if r.demand = some k then r.amount else 0) cs t

def dates := ls.map RecoveryLine.atTime ++ cs.map Reimbursement.atTime ++
  (free cs).map Reimbursement.atTime

theorem stable (a b : Moment) (h : ∀ d ∈ dates ls cs, a.before d = b.before d) :
    gross ls a = gross ls b ∧ direct cs a = direct cs b ∧ amount (free cs) a = amount (free cs) b := by
  unfold dates at h
  exact ⟨funext (fun _ => same _ _ _ _ _ (fun d m => h d (List.mem_append_of_mem_left _ (List.mem_append_of_mem_left _ m)))),
    funext (fun _ => same _ _ _ _ _ (fun d m => h d (List.mem_append_of_mem_left _ (List.mem_append_of_mem_right _ m)))),
    same Reimbursement.atTime Reimbursement.amount (free cs) a b (fun d m => h d (List.mem_append_of_mem_right _ m))⟩

def low (v : Moment → Nat) (t : Moment) : List Moment → Nat
  | [] => v t
  | u :: us => if u.before t then low v t us else min (v u) (low v t us)

theorem low_spec (v : Moment → Nat) (t : Moment) (ds : List Moment) (n : Nat) :
    n ≤ low v t ds ↔ n ≤ v t ∧ ∀ u ∈ ds, u.before t = false → n ≤ v u := by
  induction ds with
  | nil => simp [low]
  | cons u us ih =>
    cases e : u.before t <;> simp [low,e,ih,Nat.le_min, and_assoc,and_left_comm,and_comm]

def spare (k : K) (t : Moment) := gross ls t k - direct cs t k
def cap (t : Moment) (k : K) := low (spare ls cs k) t (origin :: dates ls cs)

theorem cap_spec (t : Moment) (k : K) (n : Nat) :
    n ≤ cap ls cs t k ↔ ∀ u : Moment, u.before t = false → n ≤ spare ls cs k u := by
  rw [cap,low_spec]
  constructor
  · intro h u hu
    obtain ⟨v,m,_,eq⟩ := representative (t :: dates ls cs) u
    obtain ⟨g,d,_⟩ := stable ls cs v u (fun x hx => eq x (.tail _ hx))
    have past := (eq t (.head _)).trans hu
    have ok : n ≤ spare ls cs k v := by
      simp only [List.mem_cons] at m
      rcases m with m | m | m
      · exact h.2 v (by simp [m]) past
      · exact m.symm ▸ h.1
      · exact h.2 v (.tail _ m) past
    unfold spare at *
    rwa [g,d] at ok
  · intro h
    exact ⟨h _ (by simp [Surety.Moment.before]),fun u _ => h u⟩

theorem mono : Monotone (cap ls cs) := by
  intro s t past k
  exact (cap_spec ..).mpr fun _ hu =>
    (cap_spec ls cs s k _).mp (Nat.le_refl _) _ (le_trans past hu)

theorem outside (t : Moment) (k : K)
    (miss : k ∉ cs.filterMap Reimbursement.demand) : direct cs t k = 0 := by
  induction cs with
  | nil => rfl
  | cons r rs ih =>
    cases h : r.demand with
    | none =>
      simp [List.filterMap,h] at miss
      simpa [direct,tally,h] using ih miss
    | some j =>
      simp [List.filterMap,h] at miss
      simpa [direct,tally,h,Ne.symm miss.1] using ih miss.2

def review := (origin :: dates ls cs).all fun t =>
  ((ids ls cs).all fun k => decide (direct cs t k ≤ gross ls t k)) &&
    decide (amount (free cs) t ≤ sum (cap ls cs t) (ids ls cs))

def Legal (ps : List (Posting K)) :=
  accounts (ids ls cs) (free cs) ps ∧
  ∀ t k, direct cs t k + used ps t k ≤ gross ls t k

def allocate := plan (ids ls cs) (free cs) (cap ls cs)

theorem sound (h : review ls cs = true) : Legal ls cs (allocate ls cs) := by
  simp only [review,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  have every (t : Moment) : (∀ k, direct cs t k ≤ gross ls t k) ∧
      amount (free cs) t ≤ sum (cap ls cs t) (ids ls cs) := by
    obtain ⟨v,m,past,eq⟩ := representative (dates ls cs) t
    obtain ⟨g,d,a⟩ := stable ls cs v t eq
    rw [← g,← d,← a]
    constructor
    · intro k
      by_cases mem : k ∈ cs.filterMap Reimbursement.demand
      · exact (h v m).1 k ((mem_keys ..).mpr (List.mem_append_of_mem_right _ mem))
      rw [outside cs v k mem]
      exact Nat.zero_le _
    · exact Nat.le_trans (h v m).2 (sum_le _ _ _ (fun k _ => mono ls cs v t past k))
  have ok := build (ids ls cs) (nodup _) _ (ordered cs) _ (mono ls cs) (fun t => (every t).2)
  refine ⟨ok.1,?_⟩
  intro t k
  have u : used (allocate ls cs) t k ≤ spare ls cs k t :=
    (cap_spec ..).mp (ok.2 t k) t (by simp [Surety.Moment.before])
  unfold spare at u
  have l := (every t).1 k
  omega

theorem used_mono (ps : List (Posting K)) : Monotone (used ps) := by
  intro s t past k
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    cases e : s.before p.row.atTime with
    | false =>
      simpa [used,e,le_trans e past] using Nat.add_le_add_left ih (p.share k)
    | true =>
      simp only [used,List.foldr,e,if_true] at ih ⊢
      split <;> omega

theorem complete (ps : List (Posting K)) (h : Legal ls cs ps) : review ls cs = true := by
  simp only [review,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  intro t _
  refine ⟨fun k _ => Nat.le_trans (Nat.le_add_right ..) (h.2 t k),?_⟩
  have e := balanced _ ps t (fun p m => (h.1.2 p m).1)
  rw [h.1.1] at e
  rw [← e]
  apply sum_le
  intro k _
  apply (cap_spec ..).mpr
  intro u past
  have l := used_mono ps t u past k
  have r := h.2 u k
  unfold spare
  omega

theorem review_iff : review ls cs = true ↔ ∃ ps, Legal ls cs ps :=
  ⟨fun h => ⟨_,sound ls cs h⟩,fun ⟨ps,h⟩ => complete ls cs ps h⟩

end Obligations.Audit.ReturnRegister
