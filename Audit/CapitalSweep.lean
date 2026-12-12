import Audit.CapitalReview

namespace Obligations.Audit.CapitalSweep
open IndependentGuarantee.Variation ReturnCapacity CapitalCuts
variable {K : Type} [DecidableEq K]

def Newest : Lines K → Prop
  | [] => True
  | l :: ls => (∀ x ∈ ls, l.atTime.before x.atTime = false) ∧ Newest ls

def debit (r : Row K) (l : RecoveryLine K) (n : Nat) :=
  if eligible r l then min n l.reimbursable else 0

def keep (l : RecoveryLine K) (u : Nat) (ls : Lines K) :=
  if u < l.reimbursable then {l with reimbursable := l.reimbursable-u} :: ls else ls

def sweep (r : Row K) : Lines K → Nat → Lines K
  | [],_ => []
  | l :: ls,n => keep l (debit r l n) (sweep r ls (n-debit r l n))

def fuel (r : Row K) (l : RecoveryLine K) := if eligible r l then l.reimbursable else 0

theorem perform (r : Row K) (ls : Lines K) (n : Nat) (a : Lines K) :
    List.forIn.loop (inner r) ls ⟨n,a⟩ =
      .ok ⟨n - sum (fuel r) ls,(sweep r ls n).reverse ++ a⟩ := by
  induction ls generalizing n a with
  | nil => simp [List.forIn.loop,pure,Except.pure,sweep,sum]
  | cons l ls ih =>
    let u := debit r l n
    have step : inner r l ⟨n,a⟩ = .ok (.yield ⟨n-u,keep l u a⟩) := by
      unfold inner keep
      dsimp only
      by_cases e : u < l.reimbursable
      · dsimp only [u,debit] at e ⊢; rw [if_pos e,if_pos e]; rfl
      · dsimp only [u,debit] at e ⊢; rw [if_neg e,if_neg e]; rfl
    have eq : n-u-sum (fuel r) ls = n-sum (fuel r) (l :: ls) := by
      cases h : eligible r l <;> simp [u,debit,fuel,sum,h] <;> omega
    rw [List.forIn.loop,step]
    change List.forIn.loop (inner r) ls ⟨n-u,keep l u a⟩ = _
    rw [ih,eq,sweep]
    by_cases h : u < l.reimbursable <;> simp [keep,← show u = debit r l n from rfl,h,List.reverse_cons]

theorem post (r : Row K) (ls : Lines K) (n : Nat) (room : r.amount ≤ sum (fuel r) ls) :
    outer r ⟨ls,n⟩ = .ok (.yield ⟨sweep r ls r.amount,n+r.amount⟩) := by
  simp [outer,perform,Nat.sub_eq_zero_of_le room,bind,Except.bind,pure,Except.pure]

theorem earlier (r : Row K) (ls : Lines K) (n : Nat) (t : Moment)
    (h : ∀ x ∈ ls, t.before x.atTime = false) :
    ∀ x ∈ sweep r ls n, t.before x.atTime = false := by
  induction ls generalizing n with
  | nil => simp [sweep]
  | cons l ls ih =>
    have e := ih (n-debit r l n) (fun x m => h x (.tail _ m))
    rw [sweep,keep]
    split
    · intro x m
      rcases List.mem_cons.mp m with rfl | m
      · exact h l (.head _)
      exact e _ m
    exact e

theorem ordered (r : Row K) (ls : Lines K) (n : Nat) (h : Newest ls) :
    Newest (sweep r ls n) := by
  induction ls generalizing n with
  | nil => trivial
  | cons l ls ih =>
    rw [sweep,keep]
    split
    · exact ⟨earlier _ _ _ _ h.1,ih _ h.2⟩
    exact ih _ h.2

abbrev Test (K : Type) := Moment → K → Bool
def extend (w : Test K) (r : Row K) (l : RecoveryLine K) :=
  if w l.atTime l.demand || eligible r l then l.reimbursable else 0

theorem keep_sum (w : Test K) (l : RecoveryLine K) (u : Nat) (ls : Lines K) :
    sum (value w) (keep l u ls) = (value w l - u) + sum (value w) ls := by
  cases h : w l.atTime l.demand <;> unfold keep <;> split <;> simp [sum,value,h] <;> omega

theorem lower (w : Test K) (r : Row K) (ls : Lines K) (n : Nat) :
    sum (value w) ls ≤ sum (value w) (sweep r ls n) + n := by
  induction ls generalizing n with
  | nil => exact Nat.zero_le _
  | cons l ls ih =>
    have e := ih (n-debit r l n)
    have le : debit r l n ≤ n := by unfold debit; split <;> omega
    rw [sum,sweep,keep_sum]
    omega

def Nested (w : Test K) (r : Row K) :=
  ∀ l x, eligible r l = true → w l.atTime l.demand = true →
    eligible r x = true → l.atTime.before x.atTime = false → w x.atTime x.demand = true

/-- Если резерв уменьшил выбранную сумму, все подходящие для него выплаты
вне этой суммы уже исчерпаны. -/
theorem alternative (w : Test K) (r : Row K) (ls : Lines K) (n : Nat)
    (ord : Newest ls) (nest : Nested w r) :
    sum (value w) ls ≤ sum (value w) (sweep r ls n) ∨
    ((∃ l, eligible r l = true ∧ w l.atTime l.demand = true) ∧
      sum (extend w r) ls ≤ sum (value w) (sweep r ls n) + n) := by
  induction ls generalizing n with
  | nil => exact .inl (Nat.le_refl _)
  | cons l ls ih =>
    rw [sum,sweep,keep_sum,sum]
    have tail := ih (n-debit r l n) ord.2
    cases e : eligible r l with
    | false =>
      have z : debit r l n = 0 := by simp [debit,e]
      have a : extend w r l = value w l := by simp [extend,value,e]
      rw [z,a,Nat.sub_zero,Nat.sub_zero]
      rw [z,Nat.sub_zero] at tail
      rcases tail with p | ⟨hit,p⟩
      · exact .inl (Nat.add_le_add_left p _)
      · exact .inr ⟨hit,by omega⟩
    | true =>
      cases b : w l.atTime l.demand with
      | true =>
        right
        refine ⟨⟨l,e,b⟩,?_⟩
        have a : sum (extend w r) ls = sum (value w) ls := by
          apply sum_eq
          intro x m
          cases ex : eligible r x with
          | false => simp [extend,value,ex]
          | true => simp [extend,value,nest l x e b ex (ord.1 x m)]
        have p := lower w r ls (n-debit r l n)
        rw [a]
        simp only [extend,value,b,Bool.true_or,if_true,debit,e] at p ⊢
        omega
      | false =>
        have z : value w l = 0 := by simp [value,b]
        have a : extend w r l = l.reimbursable := by simp [extend,e]
        rw [z,a]
        rcases tail with p | ⟨hit,p⟩
        · left; omega
        · by_cases small : n ≤ l.reimbursable
          · have q := lower w r ls (n-debit r l n)
            have eq : n-debit r l n = 0 := by simp [debit,e,Nat.min_eq_left small]
            left; omega
          · right
            refine ⟨hit,?_⟩
            simp only [debit,e,if_true] at p ⊢
            omega

end Obligations.Audit.CapitalSweep
