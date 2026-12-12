import Audit.ReturnRegister

namespace Obligations.Audit.CapitalCuts
open IndependentGuarantee.Variation ReturnCapacity
variable {K : Type} [DecidableEq K]

theorem append (v : K → Nat) (xs ys : List K) :
    sum v (xs ++ ys) = sum v xs + sum v ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp [sum,ih,Nat.add_assoc]

theorem rev (v : K → Nat) (xs : List K) : sum v xs.reverse = sum v xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.reverse_cons,append,ih,sum,sum,sum]; omega

theorem partition (v : K → Nat) (p : K → Bool) (xs : List K) :
    sum v ((xs.partition p).1 ++ (xs.partition p).2) = sum v xs := by
  have aux (ys a b : List K) :
      let z := List.partition.loop p ys (a,b)
      sum v (z.1 ++ z.2) = sum v ys + sum v a + sum v b := by
    induction ys generalizing a b with
    | nil => simp [List.partition.loop,append,rev,sum]
    | cons y ys ih =>
      cases h : p y <;> simp only [List.partition.loop,h,ih,sum] <;> omega
  simpa [List.partition,sum] using aux xs [] []

abbrev Lines (K : Type) := List (RecoveryLine K)
def eligible (r : Row K) (l : RecoveryLine K) :=
  byTime l.atTime r.atTime && r.demand.all (· == l.demand)

def inner (r : Row K) (l : RecoveryLine K) (acc : MProd Nat (Lines K)) :
    Except Error (ForInStep (MProd Nat (Lines K))) := do
  let n := if eligible r l then min acc.1 l.reimbursable else 0
  let left := acc.1 - n
  if n < l.reimbursable then
    pure PUnit.unit
    pure (.yield ⟨left,{l with reimbursable := l.reimbursable - n} :: acc.2⟩)
  else do
    pure PUnit.unit
    pure (.yield ⟨left,acc.2⟩)

def outer (r : Row K) (acc : MProd (Lines K) Nat) :
    Except Error (ForInStep (MProd (Lines K) Nat)) := do
  let {fst := left, snd := next} ← List.forIn.loop (inner r) acc.1 ⟨r.amount,[]⟩
  if left != 0 then throw .repaymentAllocation
  pure PUnit.unit
  pure (.yield ⟨next.reverse,acc.2+r.amount⟩)

def run (ls : Lines K) (cs : List (Row K)) : Except Error Nat := do
  let (a,b) := cs.partition (fun r => r.demand.isSome)
  let {fst := _,snd := n} ← List.forIn.loop outer (a ++ b) ⟨ls,0⟩
  return n

theorem actual (ls : Lines K) (cs : List (Row K)) :
    creditedCapital ls cs = run ls cs := by
  rfl

variable (w : Moment → K → Bool) (v : Row K → Bool)
def value (l : RecoveryLine K) := if w l.atTime l.demand then l.reimbursable else 0
def cost (r : Row K) := if v r then r.amount else 0
def closed := ∀ r l, eligible r l = true → v r = true → w l.atTime l.demand = true

theorem inner_bound (ok : closed w v) (r : Row K) (ls : Lines K) (n : Nat) (a : Lines K)
    (out : MProd Nat (Lines K))
    (h : List.forIn.loop (inner r) ls ⟨n,a⟩ = .ok out) :
    sum (value w) out.snd + (if v r then n else 0) ≤
      sum (value w) ls + sum (value w) a + (if v r then out.fst else 0) := by
  induction ls generalizing n a with
  | nil =>
    change Except.ok _ = _ at h
    cases h
    simp [sum]
  | cons l ls ih =>
    let u := if eligible r l then min n l.reimbursable else 0
    have le : u ≤ n ∧ u ≤ l.reimbursable := by dsimp only [u]; split <;> omega
    have link : v r = true → w l.atTime l.demand = false → u = 0 := by
      intro yes no
      dsimp only [u]
      split
      · rename_i e; have bad := ok r l e yes; simp [no] at bad
      · rfl
    let rest := {l with reimbursable := l.reimbursable - u}
    have step : inner r l ⟨n,a⟩ = .ok (.yield ⟨n-u,if u < l.reimbursable then rest :: a else a⟩) := by
      unfold inner
      dsimp only
      by_cases e : u < l.reimbursable
      · rw [if_pos e,if_pos e]; rfl
      · rw [if_neg e,if_neg e]; rfl
    rw [List.forIn.loop,step] at h
    have b := ih (n-u) (if u < l.reimbursable then rest :: a else a) h
    rw [sum]
    cases ev : v r <;> cases ew : w l.atTime l.demand <;>
      simp only [ev,ew,if_true,Bool.false_eq_true,if_false,true_implies] at link b ⊢ <;>
      split at b <;> simp only [sum,value,rest,ew,if_true,Bool.false_eq_true,if_false] at b ⊢ <;> omega

theorem outer_bound (ok : closed w v) (cs : List (Row K)) (ls : Lines K) (n : Nat)
    (out : MProd (Lines K) Nat) (h : List.forIn.loop outer cs ⟨ls,n⟩ = .ok out) :
    sum (cost v) cs ≤ sum (value w) ls ∧ out.snd = n + sum Reimbursement.amount cs := by
  induction cs generalizing ls n with
  | nil =>
    change Except.ok _ = _ at h
    cases h
    simp [sum]
  | cons r rs ih =>
    cases e : List.forIn.loop (inner r) ls ⟨r.amount,[]⟩ with
    | error err =>
      have bad : outer r ⟨ls,n⟩ = .error err := by simp [outer,e,bind,Except.bind]
      rw [List.forIn.loop,bad] at h
      contradiction
    | ok state =>
      obtain ⟨left,next⟩ := state
      by_cases z : left = 0
      · subst left
        have step : outer r ⟨ls,n⟩ = .ok (.yield ⟨next.reverse,n+r.amount⟩) := by
          simp [outer,e,bind,Except.bind,pure,Except.pure]
        rw [List.forIn.loop,step] at h
        obtain ⟨le,eq⟩ := ih next.reverse (n+r.amount) h
        rw [rev] at le
        have b := inner_bound w v ok r ls _ _ _ e
        simp only [sum,Nat.add_zero,ite_self] at b
        rw [sum,sum,cost]
        constructor <;> omega
      · have bad : outer r ⟨ls,n⟩ = .error .repaymentAllocation := by
          simp [outer,e,z,bind,Except.bind,throw,MonadExceptOf.throw]
        rw [List.forIn.loop,bad] at h
        contradiction

theorem bound (ok : closed w v) (ls : Lines K) (cs : List (Row K)) (n : Nat)
    (h : creditedCapital ls cs = .ok n) :
    sum (cost v) cs ≤ sum (value w) ls ∧ n = sum Reimbursement.amount cs := by
  rw [actual,run] at h
  generalize he : cs.partition (fun r => r.demand.isSome) = z at h
  obtain ⟨a,b⟩ := z
  cases e : List.forIn.loop outer (a ++ b) ⟨ls,0⟩ with
  | error err => simp [e,bind,Except.bind] at h
  | ok state =>
    obtain ⟨rem,total⟩ := state
    simp [e,bind,Except.bind,pure,Except.pure] at h
    have l := outer_bound w v ok _ _ _ _ e
    have eq (f : Row K → Nat) : sum f (a ++ b) = sum f cs := by
      simpa only [he] using partition f (fun r => r.demand.isSome) cs
    simpa [eq,h] using l

end Obligations.Audit.CapitalCuts
