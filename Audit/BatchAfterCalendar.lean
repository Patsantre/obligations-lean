import Audit.BatchAfterSetoff

namespace Obligations.Audit.BatchAfterCalendar
open BatchPayments BatchTitleBook BatchMixedPayments BatchAfterBook BatchAfterSetoff
variable {P Q R : Type} [DecidableEq P]
variable (plan : String → Line P Q R) (docs : List String)
  (source : String → BatchRepayments.Payment P) (ids : List String)
  (k : String) (used : Nat) (d e : Nat)

def extendsTo (a b : Closing) :=
  a.original.receipt = b.original.receipt ∧ a.original.acquired = b.original.acquired ∧
  a.setoff = b.setoff ∧ b.left ≤ a.left ∧ a.paid ≤ b.paid ∧ a.excess ≤ b.excess ∧
  a.done ≤ b.done ∧ b.paid + b.left = a.paid + a.left ∧
  b.original.later - a.original.later = (a.left - b.left) + (b.excess - a.excess)

private theorem more (a b : Row)
    (same : a.receipt = b.receipt) (base : a.posted = b.posted)
    (acq : a.acquired = b.acquired) (cash : a.later ≤ b.later) :
    extendsTo (adjust k used a) (adjust k used b) := by
  simp only [extendsTo,adjust,Closing.left,Closing.principal,Closing.paid,Closing.excess,Closing.done,
    same,base,acq]
  exact ⟨trivial,trivial,trivial,by omega,by omega,by omega,by omega,by omega,by omega⟩

def sequence (ks : List String) (rs : List Answer) (day : Nat) :=
  (book (BatchRepayments.follow plan docs day source ids) plan ks rs).map (adjust k used)

inductive Progress : List Closing → List Closing → Prop where
  | nil : Progress [] []
  | cons {a b as bs} : extendsTo a b → Progress as bs → Progress (a::as) (b::bs)

theorem each (le : d ≤ e) (ks : List String) (rs : List Answer) :
    Progress (sequence plan docs source ids k used ks rs d)
      (sequence plan docs source ids k used ks rs e) := by
  induction ks generalizing rs with
  | nil => cases rs <;> exact .nil
  | cons i ks ih =>
    cases rs with
    | nil => exact .nil
    | cons r rs =>
      refine Progress.cons (more k used
        (row (BatchRepayments.follow plan docs d source ids) i r (plan i))
        (row (BatchRepayments.follow plan docs e source ids) i r (plan i)) ?_ ?_ ?_ ?_) (ih rs)
      all_goals cases plan i <;> first | rfl | exact Nat.le_refl _ |
        exact BatchAfterDates.monotone plan docs source i d e ids le

theorem aggregate (as bs : List Closing) (h : Progress as bs) :
    sum Closing.setoff as = sum Closing.setoff bs ∧
    sum Closing.left bs ≤ sum Closing.left as ∧
    sum Closing.paid as ≤ sum Closing.paid bs ∧
    sum Closing.excess as ≤ sum Closing.excess bs ∧
    sum Closing.done as ≤ sum Closing.done bs ∧
    sum Closing.paid bs + sum Closing.left bs = sum Closing.paid as + sum Closing.left as := by
  induction h with
  | nil => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,rfl⟩
  | cons step _ ih =>
    obtain ⟨_,_,u,l,p,x,f,t,_⟩ := step
    obtain ⟨same,debt,paid,over,done,total⟩ := ih
    simp only [sum]
    exact ⟨by rw [u,same],Nat.add_le_add l debt,Nat.add_le_add p paid,
      Nat.add_le_add x over,Nat.add_le_add f done,by omega⟩

theorem stays_closed (as bs : List Closing) (h : Progress as bs)
    (empty : sum Closing.left as = 0) :
    sum Closing.left bs = 0 ∧ sum Closing.paid bs = sum Closing.paid as := by
  obtain ⟨_,le,_,_,_,balance⟩ := aggregate as bs h
  exact ⟨by omega,by omega⟩


open Consistency Composition BatchSettlement BatchHandovers BatchIdentityFields

theorem all_dates {I : Type} (c : Cash P Q R) (q : BatchAssigned.Request P)
    (reading : WireConsistency.Reading) (a : Assessment (BatchParagraphs.Input P) Unit)
    (src : BatchTiming.Source P) (cut : Surety.Moment) (s : Archive P) (req : I → Request P)
    (valid : BatchAssigned.scope plan docs source ids k c q reading a)
    (h : (BatchMixedPayments.model src cut reading plan s req docs).admissible a) :
    ∃ ys y u, BatchAssignedBook.result plan docs source ids k c q reading a ys y u src cut s req ∧
      (∀ day, q.day ≤ day → BatchAfterSetoff.final plan docs source ids k c q a ys y u day) ∧
      ∀ a b, q.day ≤ a → a ≤ b →
        Progress (ledger plan docs source ids k q ys u a) (ledger plan docs source ids k q ys u b) := by
  obtain ⟨ys,y,u,w,proof⟩ :=
    BatchAfterSetoff.realizable plan docs source ids k c q reading a src cut s req valid h
  exact ⟨ys,y,u,w,proof,fun a b _ le =>
    each plan docs source ids k _ a b le (BatchWires.unique docs) ys⟩

end Obligations.Audit.BatchAfterCalendar
