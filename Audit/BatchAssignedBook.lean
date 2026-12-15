import Audit.BatchAssigned

namespace Obligations.Audit.BatchAssignedBook
open Consistency Composition BatchTimeline BatchPayments BatchSettlement BatchMixedPayments
open BatchHandovers BatchTitleBook BatchIdentityFields BatchAssigned
open Surety (Moment)
open WireConsistency (Reading)
variable {I P Q R : Type} [DecidableEq P]
variable (plan : String → Line P Q R) (docs : List String)
  (source : String → BatchRepayments.Payment P) (ids : List String)
  (k : String) (c : Cash P Q R) (q : BatchAssigned.Request P) (reading : Reading)
  (a : Assessment (BatchParagraphs.Input P) Unit) (rs : List Answer) (x : Base I P)
  (z : AssignedSetoff.Result P)

private theorem ending (pay : String → List Nat)
    (check : Ledger P → String → Answer → Line P Q R → Prop) (b : Ledger P)
    (front : List String) (pre : List Answer) (r : Answer)
    (h : rows check plan b (front ++ [k]) (pre ++ [r])) :
    sum Row.remaining (book pay plan (front ++ [k]) (pre ++ [r])) =
    sum Row.remaining (book pay plan front pre) + (row pay k r (plan k)).remaining := by
  induction front generalizing b pre with
  | nil =>
    cases pre with
    | nil => simp [book,sum]
    | cons t ts =>
      cases ts <;> exact False.elim h.2
  | cons i front ih =>
    cases pre with
    | nil =>
      cases front <;> exact False.elim h.2
    | cons t ts =>
      change (row pay i t (plan i)).remaining +
          sum Row.remaining (book pay plan (front ++ [k]) (ts ++ [r])) =
        ((row pay i t (plan i)).remaining + sum Row.remaining (book pay plan front ts)) + _
      rw [ih _ ts h.2,Nat.add_assoc]

def balancesAfter :=
  let pay := payments plan docs source ids q
  let zs := book pay plan (BatchWires.unique docs) rs
  let used := z.ledger.applied q.notice.id
  let debt := sum Row.remaining zs - used
  used ≤ sum Row.remaining zs ∧
  sum Row.repaid zs + used + debt = sum Row.acquired zs ∧
  BatchCash.total x.1.ledger.book =
    BatchCash.total a.history.1 + (sum Row.extinguished zs + used) + debt ∧
  ∃ front pre r, BatchWires.unique docs = front ++ [k] ∧ rs = pre ++ [r] ∧
    debt = sum Row.remaining (book pay plan front pre) + z.holderRemaining

theorem balance (line : plan k = .cash c)
    (joint : joined plan docs source ids k c q reading a rs x z) :
    balancesAfter plan docs source ids k q a rs x z := by
  obtain ⟨all,front,pre,r,keys,answers,ok⟩ := joint
  obtain ⟨_,_,_,_,conserved,_,_,_,_,_⟩ := ok
  let pay := payments plan docs source ids q
  let p := row pay k r (.cash c)
  have payEq : p.repaid + p.remaining = p.acquired := by
    unfold Row.repaid Row.remaining
    omega
  have split : p.remaining = z.ledger.applied q.notice.id + z.holderRemaining := by
    rw [Nat.add_assoc] at conserved
    exact Nat.add_left_cancel (payEq.trans conserved.symm)
  have ev := all.1.1
  rw [keys,answers] at ev
  have last : sum Row.remaining (book pay plan (BatchWires.unique docs) rs) =
      sum Row.remaining (book pay plan front pre) + (z.ledger.applied q.notice.id + z.holderRemaining) := by
    rw [keys,answers,ending plan k pay _ _ front pre r ev,line,← split]
  have base := all.1.2.2.1
  have total := all.1.2.2.2.2.1
  unfold balancesAfter
  dsimp only
  simp only [pay,payments] at last ⊢
  refine ⟨?_,?_,?_,front,pre,r,keys,answers,?_⟩ <;> omega

variable (src : BatchTiming.Source P) (cut : Moment) (s : Archive P)
  (req : I → BatchIdentityFields.Request P)

def result :=
  Witness (BatchMixedPayments.model src cut reading plan s req docs) a (rs,x) ∧
  joined plan docs source ids k c q reading a rs x z ∧
  balancesAfter plan docs source ids k q a rs x z

theorem exists_result (valid : scope plan docs source ids k c q reading a)
    (h : (BatchMixedPayments.model src cut reading plan s req docs).admissible a) :
    ∃ ys y u, result plan docs source ids k c q reading a ys y u src cut s req := by
  obtain ⟨ys,y,u,w,j⟩ := BatchAssigned.realizable plan docs source ids k c q reading a src cut s req valid h
  exact ⟨ys,y,u,w,j,balance plan docs source ids k c q reading a ys y u valid.2.1 j⟩

theorem determined (ys : List Answer) (y : Base I P) (u : AssignedSetoff.Result P)
    (date : AssignedBar.delivered (facts plan docs source ids k c q reading))
    (one : result plan docs source ids k c q reading a rs x z src cut s req)
    (two : result plan docs source ids k c q reading a ys y u src cut s req) :
    (rs,x,z) = (ys,y,u) := by
  have eq := BatchMixedPayments.determined src cut reading plan s req docs a _ _ one.1 two.1
  obtain ⟨_,_,_,_,_,_,w⟩ := one.2.1
  obtain ⟨_,_,_,_,_,_,v⟩ := two.2.1
  have same := AssignedBar.unique _ date z u w.1 v.1
  cases Prod.mk.inj eq with
  | intro e f => rw [e,f,same]

end Obligations.Audit.BatchAssignedBook
