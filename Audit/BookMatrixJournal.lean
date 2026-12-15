import Audit.BookMatrixMembers
namespace Obligations.Audit.BookMatrix
open PluralObligation
variable {n m : Nat}

variable {P : Type} [DecidableEq P] {face : Nat} {d : Division n face}
variable (people : Parties P n)
structure Transfer (P : Type) (n : Nat) where
  forWhom : Fin n
  recipient : P
  authority : ProperRecipient.Authority
  amount : Nat

def effective (t : Transfer P n) : Prop :=
  t.recipient = people.member t.forWhom ∨ t.authority.bindsCreditor = true

instance (t : Transfer P n) : Decidable (effective people t) := by
  unfold effective
  infer_instance

abbrev Ledger (d : Division n face) := Account (.severalCreditors d)

def post (a : Ledger d) (t : Transfer P n) :=
  a.handTo people t.forWhom t.recipient t.authority t.amount

def applied (ts : List (Transfer P n)) (i : Fin n) :=
  ts.foldr (fun t rest => if t.forWhom = i ∧ effective people t then t.amount + rest else rest) 0

def balanced (a : Ledger d) := sumMembers n a.claimAmount = a.remaining

theorem step (a : Ledger d) (ok : balanced a) (t : Transfer P n) :
    balanced (post people a t) ∧ ∀ i, (post people a t).claimAmount i =
      a.claimAmount i - (if t.forWhom = i ∧ effective people t then t.amount else 0) := by
  by_cases valid : effective people t
  · have cap : a.claimAmount t.forWhom ≤ a.remaining :=
      Nat.le_trans (le_total _ _) (Nat.le_of_eq ok)
    have bound : a.creditable t.forWhom t.amount = min t.amount (a.claimAmount t.forWhom) := by
      rw [Account.creditable,Nat.min_eq_left cap]
    have h : post people a t = a.post t.forWhom t.amount := if_pos valid
    rw [h]
    have value (i : Fin n) : (a.post t.forWhom t.amount).claimAmount i =
        a.claimAmount i - (if t.forWhom = i ∧ effective people t then t.amount else 0) := by
      by_cases same : t.forWhom = i
      · subst i
        simp only [Account.claimAmount,Account.post,Account.attributed,List.foldr,
          if_true,bound,valid,and_true]
        omega
      simp [Account.claimAmount,Account.post,Account.attributed,same]
    refine ⟨?_,value⟩
    have e : (a.post t.forWhom t.amount).claimAmount =
        net a.claimAmount (single t.forWhom (min t.amount (a.claimAmount t.forWhom))) := by
      funext i
      rw [value]
      by_cases same : i = t.forWhom
      · subst i; simp [net,single,valid]; omega
      simp [net,single,same,Ne.symm same]
    have le (i : Fin n) : single t.forWhom (min t.amount (a.claimAmount t.forWhom)) i ≤
        a.claimAmount i := by
      by_cases same : i = t.forWhom <;> simp [same,single,Nat.min_le_right]
    have s := minus a.claimAmount _ le
    rw [point,show sumMembers n a.claimAmount = _ from ok] at s
    have z := a.conserved t.forWhom t.amount
    rw [bound] at z
    unfold balanced
    rw [e]
    unfold net
    omega
  have h : post people a t = a := if_neg valid
  rw [h]
  exact ⟨ok,by simp [valid]⟩

theorem replay (a : Ledger d) (ok : balanced a) (ts : List (Transfer P n)) :
    balanced (ts.foldl (post people) a) ∧
    ∀ i, (ts.foldl (post people) a).claimAmount i = a.claimAmount i - applied people ts i := by
  induction ts generalizing a with
  | nil => exact ⟨ok,fun _ => rfl⟩
  | cons t ts ih =>
    obtain ⟨valid,v⟩ := step people a ok t
    obtain ⟨b,h⟩ := ih _ valid
    refine ⟨b,fun i => ?_⟩
    rw [List.foldl,h,v]
    simp only [applied,List.foldr,Nat.sub_sub]
    split <;> simp

def ledger (d : Division n face) (ts : List (Transfer P n)) : Ledger d :=
  ts.foldl (post people) (Account.start _)

theorem each (d : Division n face) (ts : List (Transfer P n)) :
    sumMembers n (ledger people d ts).claimAmount = (ledger people d ts).remaining ∧
    ∀ i, (ledger people d ts).claimAmount i = d.amount i - applied people ts i := by
  have ok : balanced (Account.start (.severalCreditors d)) := d.covers
  exact replay people _ ok ts

end Obligations.Audit.BookMatrix
