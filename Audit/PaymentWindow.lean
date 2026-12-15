import Audit.SplitRun

namespace Obligations.Audit.PaymentWindow
open ClaimTransfer LedgerGrid AccountFlow
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (c : Series String P I) (keep : Row String P I → Bool)

def active (t : Moment) (r : Row String P I) :=
  r ∈ c.base.payments ∧ VisiblePayments.visible c.base.claim.id c.base.opening t
    c.base.opensBeforeEntries r ∧ keep r = true

def trace (t : Moment) (s b : State c) :=
  ∃ rs, c.base.paymentRows t = .ok rs ∧ PaidBefore.replay c (rs.filter keep) s = .ok b

theorem member (t : Moment) (rs : List (Row String P I)) (rows : c.base.paymentRows t = .ok rs)
    (r : Row String P I) : r ∈ rs.filter keep ↔ active c keep t r := by
  rw [List.mem_filter,VisiblePayments.exact _ _ _ _ _ _ rows]
  simp only [active,and_assoc]

theorem grow (t cut : Moment) (le : cut.before t = false) (r : Row String P I)
    (h : active c keep t r) : active c keep cut r := by
  obtain ⟨m,⟨eq,a,b⟩,k⟩ := h
  exact ⟨m,⟨eq,by simp [Moment.before] at a le ⊢; omega,b⟩,k⟩

theorem restrict (t cut : Moment) (r : Row String P I) (h : active c keep cut r)
    (le : t.before r.time = false) : active c keep t r :=
  ⟨h.1,⟨h.2.1.1,le,h.2.1.2.2⟩,h.2.2⟩

theorem extension (xs ys : List (Row String P I)) (s a b : State c)
    (short : PaidBefore.replay c xs s = .ok a)
    (long : PaidBefore.replay c (xs ++ ys) s = .ok b) :
    b.stages = a.stages ∧ Paid a.account b.account := by
  induction xs generalizing s with
  | nil => cases short; exact SplitRun.replay c ys _ _ long
  | cons r rs ih =>
    rw [PaidBefore.replay] at short
    rw [List.cons_append,PaidBefore.replay] at long
    obtain ⟨_,x,h⟩ := (FileFlow.bind_ok ..).mp short
    obtain ⟨_,y,e⟩ := (FileFlow.bind_ok ..).mp long
    cases Except.ok.inj (x.symm.trans y)
    exact ih _ h e

theorem ordered (t cut : Moment) (le : cut.before t = false) (s a b : State c)
    (short : trace c keep t s a) (long : trace c keep cut s b) : Paid a.account b.account := by
  obtain ⟨xs,hx,rx⟩ := short
  obtain ⟨ys,hy,ry⟩ := long
  have sub (x) (m : x ∈ xs.filter keep) : x ∈ ys.filter keep :=
    (member c keep _ _ hy x).mpr (grow c keep _ _ le x ((member c keep _ _ hx x).mp m))
  have down (x) (m : x ∈ xs.filter keep) (y) (n : y ∈ ys.filter keep)
      (lt : y.time.before x.time = true) : y ∈ xs.filter keep := by
    have d := ((member c keep _ _ hx x).mp m).2.1.2.1
    exact (member c keep _ _ hx y).mpr (restrict c keep t cut y ((member c keep _ _ hy y).mp n)
      (by simp [Moment.before] at d lt ⊢; omega))
  obtain ⟨tail,e⟩ := PaymentPrefix.initial _ _
    (OpeningRows.filtered _ _ (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ hx))
    (OpeningRows.filtered _ _ (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ hy))
    sub down
  rw [e] at ry
  exact (extension c _ tail _ _ _ rx ry).2

theorem finalRow (cut : Moment) (s b : State c) (long : trace c keep cut s b)
    (read : ∀ r, active c keep cut r → ∃ a, c.atTime r.time = .ok a ∧ trace c keep r.time s a) :
    b = s ∨ ∃ r, active c keep cut r ∧ c.atTime r.time = .ok b := by
  obtain ⟨ys,hy,ry⟩ := long
  by_cases empty : ys.filter keep = []
  · rw [empty] at ry; cases ry; exact .inl rfl
  have sorted := OpeningRows.filtered ys keep
    (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ hy)
  obtain ⟨r,m,last⟩ := PriorPeak.latest _ sorted empty
  have v := (member c keep _ _ hy r).mp m
  obtain ⟨a,h,xs,hx,rx⟩ := read r v
  have same : xs.filter keep = ys.filter keep := by
    refine OpeningRows.unique _ _ (OpeningRows.filtered _ _
      (VisiblePayments.preserves _ _ _ _ PaymentPrefix.sorted trivial PaymentPrefix.insert _ _ hx)) sorted ?_
    intro x
    rw [member c keep _ _ hx,member c keep _ _ hy]
    exact ⟨grow c keep _ _ v.2.1.2.1 x,fun n => restrict c keep _ _ x n
      (last _ ((member c keep _ _ hy x).mpr n))⟩
  rw [same] at rx
  cases Except.ok.inj (rx.symm.trans ry)
  exact .inr ⟨r,v,h⟩

end Obligations.Audit.PaymentWindow
