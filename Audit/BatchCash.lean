import Audit.BatchChronology

namespace Obligations.Audit.BatchCash
open Discharge BatchPayments BatchSettlement BatchTimeline
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (ns : Notices P) (b : Ledger P) (e : Event P) (r : Answer)

def paid (d : Duty String P) := sum Delay.Entry.amount d.case.schedule.paid
def total (book : Ledger P) := sum paid book.duties

theorem append (xs ys : List Delay.Entry) :
    sum Delay.Entry.amount (xs ++ ys) = sum Delay.Entry.amount xs + sum Delay.Entry.amount ys := by
  induction xs <;> simp_all [sum,Nat.add_assoc]

theorem record_paid (d : Duty String P) :
    paid (record e r d) = paid d + applied e.payment r d.target := by
  unfold paid
  change sum _ (_ ++ entries e r d.target) = _
  rw [append]
  dsimp only [entries]
  split <;> simp_all [sum]

def count (ds : List (Duty String P)) (k : Debt P) := (ds.filter (·.target == k)).length

theorem count_cons (d : Duty String P) (ds : List (Duty String P)) (k : Debt P) :
    count (d :: ds) k = if d.target = k then count ds k + 1 else count ds k := by
  by_cases h : d.target = k
  · simp [count,List.filter,h]
  · simp [count,List.filter,h,(beq_eq_false_iff_ne _ _).mpr h]

theorem updated (ds : List (Duty String P)) :
    sum paid (ds.map (record e r)) = sum paid ds +
      count ds e.payment.first * r.1.first + count ds e.payment.second * r.1.second := by
  have diff : e.payment.first ≠ e.payment.second :=
    fun h => e.payment.distinct (congrArg Target.contract h)
  induction ds with
  | nil => simp [count,sum]
  | cons d ds ih =>
    rw [List.map,sum,record_paid,ih,sum]
    rw [count_cons,count_cons]
    unfold applied
    by_cases h : d.target = e.payment.first
    · simp [h,diff,Nat.succ_mul]
      omega
    by_cases g : d.target = e.payment.second
    · simp [g,Ne.symm diff,Nat.succ_mul]
      omega
    simp [h,g]
    omega

theorem once (stamp : Moment) (l : Setoff.Result P) (run : Setoff.evaluate b ns stamp = .ok l)
    (k : Debt P) (n : Nat) (ok : opening stamp stamp l k = some n) :
    count b.duties k = 1 := by
  have one : count l.book.duties k = 1 := by
    cases f : l.book.findDuty k with
    | error err => simp [opening,Book.remaining,f,bind,Except.bind,Except.toOption] at ok
    | ok d =>
      unfold count
      cases h : l.book.duties.filter (·.target == k) with
      | nil => simp [Book.findDuty,h] at f
      | cons x tail =>
        cases tail with
        | nil => rfl
        | cons => simp [Book.findDuty,h] at f
  rw [Setoff.evaluate_preserves_book _ _ _ _ run] at one
  have cap : count (b.throughDate stamp).duties k = count b.duties k := by
    unfold Book.throughDate
    dsimp only
    induction b.duties with
    | nil => rfl
    | cons h t ih =>
      rw [List.map,count_cons,count_cons,ih]
      rfl
  exact cap.symm.trans one

theorem balance (ok : accepted ns b e r) :
    total (write b e r) + r.2 .unapplied = total b + e.payment.cash := by
  obtain ⟨l,m,run,⟨x,y,k,left,right,_,w⟩,_⟩ := ok
  have a := once ns b _ _ run _ _ left
  have c := once ns b _ _ run _ _ right
  have cash : r.2 .unapplied + r.1.total = e.payment.cash := w.1.2.2.2
  change sum paid (b.duties.map (record e r)) + _ = sum paid b.duties + _
  rw [updated,a,c,Nat.one_mul,Nat.one_mul]
  unfold PaymentAllocation.Amounts.total at cash
  omega

theorem conserved (es : List (Event P)) (rs : List Answer) (ok : path ns b es rs) :
    total (updateBook b es rs) + sum (fun x => x.2 .unapplied) rs =
      total b + sum (fun h => h.payment.cash) es := by
  induction es generalizing b rs with
  | nil => cases rs <;> simp_all [path,sum,updateBook]
  | cons h tail ih =>
    cases rs with
    | nil => contradiction
    | cons x rest =>
      rw [path] at ok
      have head := balance _ _ _ _ ok.1
      have next := ih _ _ ok.2
      rw [updateBook,sum,sum]
      omega

theorem after_setoff (seen : Moment) (l : Setoff.Result P) (run : Setoff.evaluate b ns seen = .ok l) :
    total l.book = total b := by
  rw [Setoff.evaluate_preserves_book _ _ _ _ run]
  change sum paid (b.throughDate seen).duties = sum paid b.duties
  unfold Book.throughDate
  dsimp only
  induction b.duties with
  | nil => rfl
  | cons h t ih =>
    rw [List.map,sum,sum,ih]
    rfl

theorem final_balance {I : Type} (s : BatchIdentityFields.Archive P)
    (req : I → BatchIdentityFields.Request P) (cut : Moment) (es : List (Event P))
    (a : Consistency.Assessment (BatchParagraphs.Input P) Unit) (rs : List Answer) (x : Base I P)
    (w : Consistency.Composition.Witness (BatchChronology.model s req cut es) a (rs,x)) :
    total x.1.ledger.book + sum (fun z => z.2 .unapplied) rs =
      total a.history.1 + sum (fun h => h.payment.cash) es := by
  obtain ⟨_,result,base⟩ := (BatchChronology.exact ..).mp w
  rw [after_setoff _ _ _ _ base.1.1.1.1]
  exact conserved _ _ _ _ ((replay_iff ..).mp result)

end Obligations.Audit.BatchCash
