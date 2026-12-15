import Audit.BatchAfterDates

namespace Obligations.Audit.BatchAfterBook
open BatchPayments BatchTitleBook BatchMixedPayments BatchSettlement BatchTimeline
open BatchWires (unique occurrences)

structure Closing where
  original : Row
  setoff : Nat

def Closing.principal (v : Closing) := v.original.acquired - v.setoff
def Closing.paid (v : Closing) := min v.original.later v.principal
def Closing.excess (v : Closing) := v.original.later - v.principal
def Closing.left (v : Closing) := v.principal - v.original.later
def Closing.done (v : Closing) := v.original.posted - v.original.acquired + v.paid + v.setoff

variable (k : String) (used : Nat)
def adjust (v : Row) : Closing := ⟨v,if v.receipt = k then used else 0⟩

theorem untouched (v : Row) (other : v.receipt ≠ k) :
    let a := adjust k used v
    a.paid = v.repaid ∧ a.excess = v.excess ∧ a.left = v.remaining ∧ a.done = v.extinguished := by
  simp [adjust,other,Closing.paid,Closing.excess,Closing.left,Closing.done,Closing.principal,
    Row.repaid,Row.excess,Row.remaining,Row.extinguished]

theorem totals (vs : List Row)
    (bound : ∀ v ∈ vs, (adjust k used v).setoff ≤ v.acquired ∧ v.acquired ≤ v.posted) :
    let zs := vs.map (adjust k used)
    sum Closing.paid zs + sum Closing.excess zs = sum Row.later vs ∧
    sum Closing.paid zs + sum Closing.setoff zs + sum Closing.left zs = sum Row.acquired vs ∧
    sum Closing.done zs + sum Closing.left zs = sum Row.posted vs := by
  induction vs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons v vs ih =>
    obtain ⟨cash,debt,book⟩ := ih (fun y mem => bound y (List.mem_cons_of_mem _ mem))
    obtain ⟨le,cap⟩ := bound v (List.mem_cons_self ..)
    simp only [List.map,sum,Closing.paid,Closing.left,Closing.principal,Closing.excess,Closing.done]
    change (adjust k used v).setoff ≤ (adjust k used v).original.acquired at le
    change (adjust k used v).original.acquired ≤ (adjust k used v).original.posted at cap
    simp only [adjust] at *
    exact ⟨by omega,by omega,by omega⟩

variable {P Q R : Type} [DecidableEq P]
variable (plan : String → Line P Q R) (follow : String → List Nat)

theorem receipts (check : Ledger P → String → Answer → Line P Q R → Prop) (b : Ledger P)
    (ks : List String) (rs : List Answer) (h : rows check plan b ks rs) :
    (book follow plan ks rs).map Row.receipt = ks := by
  induction ks generalizing b rs with
  | nil => cases rs <;> rfl
  | cons i ks ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      change (row follow i r (plan i)).receipt :: (book follow plan ks rs).map Row.receipt = _
      rw [ih _ rs h.2]
      cases plan i <;> rfl

theorem last (check : Ledger P → String → Answer → Line P Q R → Prop) (b : Ledger P)
    (front : List String) (pre : List Answer) (r : Answer)
    (h : rows check plan b (front ++ [k]) (pre ++ [r])) :
    book follow plan (front ++ [k]) (pre ++ [r]) =
      book follow plan front pre ++ [row follow k r (plan k)] := by
  induction front generalizing b pre with
  | nil =>
    cases pre with
    | nil => rfl
    | cons t ts => cases ts <;> exact False.elim h.2
  | cons i front ih =>
    cases pre with
    | nil => cases front <;> exact False.elim h.2
    | cons t ts =>
      exact congrArg (row follow i t (plan i) :: ·) (ih _ ts h.2)

theorem total_used (vs : List Row) :
    sum Closing.setoff (vs.map (adjust k used)) = occurrences k (vs.map Row.receipt) * used := by
  induction vs with
  | nil => simp [sum,occurrences]
  | cons v vs ih =>
    rw [List.map,sum,ih]
    by_cases h : v.receipt = k
    · simp [occurrences,adjust,h,List.filter,Nat.add_mul,Nat.add_comm]
    · simp [occurrences,adjust,h,List.filter,(beq_eq_false_iff_ne _ _).mpr h]


theorem unique_hit (docs : List String) (vs : List Row)
    (keys : vs.map Row.receipt = unique docs) (hit : k ∈ unique docs) :
    sum Closing.setoff (vs.map (adjust k used)) = used := by
  rw [total_used,keys,BatchWires.once,if_pos ((BatchWires.member ..).mp hit),Nat.one_mul]

theorem limit (pre : List Row) (v : Row) (right : v.receipt = k)
    (sufficient : used ≤ v.acquired)
    (once : sum Closing.setoff ((pre ++ [v]).map (adjust k used)) = used) :
    ∀ x ∈ pre ++ [v], (adjust k used x).setoff ≤ x.acquired := by
  induction pre with
  | nil =>
    intro x h
    simp at h
    subst x
    simpa [adjust,right] using sufficient
  | cons y ys ih =>
    have lower : ∀ ts : List Row, used ≤ sum Closing.setoff ((ts ++ [v]).map (adjust k used)) := by
      intro ts
      induction ts with
      | nil => simp [sum,adjust,right]
      | cons t ts ind =>
        rw [List.cons_append,List.map,sum]
        exact Nat.le_trans ind (Nat.le_add_left ..)
    rw [List.cons_append,List.map,sum] at once
    have le := lower ys
    have zero : (adjust k used y).setoff = 0 := by omega
    rw [zero,Nat.zero_add] at once
    intro x h
    rcases List.mem_cons.mp h with eq|tail
    · subst x; rw [zero]; exact Nat.zero_le _
    · exact ih once x tail

theorem bounded (docs : List String) (check : Ledger P → String → Answer → Line P Q R → Prop)
    (b : Ledger P) (front : List String) (pre : List Answer) (r : Answer)
    (keys : unique docs = front ++ [k])
    (h : rows check plan b (unique docs) (pre ++ [r]))
    (sufficient : used ≤ (row follow k r (plan k)).acquired) :
    let vs := book follow plan (unique docs) (pre ++ [r])
    sum Closing.setoff (vs.map (adjust k used)) = used ∧
    ∀ x ∈ vs, (adjust k used x).setoff ≤ x.acquired := by
  have hit : k ∈ unique docs := by rw [keys]; simp [ChoiceLossBook.mem_append]
  have once := unique_hit k used docs _ (receipts plan follow check b _ _ h) hit
  refine ⟨once,?_⟩
  rw [keys] at h once ⊢
  rw [last k plan follow check b front pre r h] at once ⊢
  exact limit k used _ _ (by cases plan k <;> rfl) sufficient once

end Obligations.Audit.BatchAfterBook
