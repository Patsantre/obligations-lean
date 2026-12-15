import Audit.BatchSetoffTrace

namespace Obligations.Audit.BatchSetoffDates
open BatchPayments BatchSetoffTrace

def applied (day : Nat) : List Block → Nat
  | [] => 0
  | h::t => if h.day ≤ day then h.amount + applied day t else 0

theorem upper (day : Nat) (bs : List Block) : applied day bs ≤ sum Block.amount bs := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons h t ih => rw [applied,sum]; split <;> omega

theorem monotone (i j : Nat) (le : i ≤ j) (bs : List Block) : applied i bs ≤ applied j bs := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons h t ih => rw [applied,applied]; split <;> split <;> omega

theorem last (day : Nat) (bs : List Block) (endTime : ∀ b ∈ bs, b.day ≤ day) :
    applied day bs = sum Block.amount bs := by
  induction bs with
  | nil => rfl
  | cons h t ih =>
    rw [applied,sum,if_pos (endTime h (List.mem_cons_self ..)),ih]
    exact fun b m => endTime b (List.mem_cons_of_mem _ m)

variable (cash : Nat → Nat) (active face : Nat)
  (since used : Nat) (bs : List Block)

/-- Зачёты, заявленные позже дня d, не вытесняют платежи,
уже погасившие долг к концу d. -/
theorem priority (increasing : ∀ i j, i ≤ j → cash i ≤ cash j)
    (day : Nat) (ha : used ≤ active) (hp : used ≤ face)
    (ok : checked cash active face since used bs) :
    min (cash (day+1)) (face-(used+applied day bs)) =
      min (cash (day+1)) (face-(used+sum Block.amount bs)) := by
  induction bs generalizing since used with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨_,id,pack,tail⟩ := ok
    rw [applied]
    split
    · obtain ⟨a,p,_,_⟩ := single cash active face h used ha hp pack
      rw [sum,← Nat.add_assoc,← Nat.add_assoc]
      exact ih _ _ a p tail
    · have h' : checked cash active face h.day used (h::t) :=
        ⟨Nat.le_refl _,id,pack,tail⟩
      have stable := no_retroactive cash active face increasing _ _ _ ha hp h'
      have le := increasing (day+1) h.day (by omega)
      omega

def paid (day : Nat) := min (cash (day+1)) (face - applied day bs)
def left (day : Nat) := face - applied day bs - cash (day+1)
def over (day : Nat) := cash (day+1) - paid cash face bs day

theorem dates (increasing : ∀ i j, i ≤ j → cash i ≤ cash j)
    (ok : checked cash active face 0 0 bs) (d e : Nat) (time : d ≤ e) :
    paid cash face bs d ≤ paid cash face bs e ∧
    left cash face bs e ≤ left cash face bs d ∧ over cash face bs d ≤ over cash face bs e ∧
    left cash face bs d - left cash face bs e =
      (applied e bs - applied d bs) + (paid cash face bs e - paid cash face bs d) ∧
    paid cash face bs e + applied e bs + left cash face bs e = face := by
  have a := priority cash active face 0 0 bs increasing d (Nat.zero_le _) (Nat.zero_le _) ok
  have b := priority cash active face 0 0 bs increasing e (Nat.zero_le _) (Nat.zero_le _) ok
  have limit := (safe cash active face increasing 0 0 bs (Nat.zero_le _) (Nat.zero_le _) ok).2.1
  have later := increasing (d+1) (e+1) (by omega)
  have change := monotone d e time bs
  have bound := upper e bs
  simp only [over,left,paid]
  have step (i x : Nat) (le : i ≤ face) : min x (face-i) + i + (face-i-x) = face := by omega
  have final := step (applied e bs) (cash (e+1)) (by omega)
  have old := step (applied d bs) (cash (d+1)) (by omega)
  have inc : min (cash (d+1)) (face-applied d bs) ≤ min (cash (e+1)) (face-applied e bs) := by
    simp only [Nat.zero_add] at a b
    rw [a,b]
    omega
  have excess (x y : Nat) : x - min x y = x - y := by omega
  refine ⟨inc,?_,?_,?_,final⟩
  · clear a b; omega
  · rw [excess,excess]; clear a b inc old final; omega
  · clear a b; omega

end Obligations.Audit.BatchSetoffDates
