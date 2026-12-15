import Audit.BatchAfterPayment

namespace Obligations.Audit.BatchAfterSetoff
open Consistency Composition BatchTimeline BatchPayments BatchSettlement BatchMixedPayments
open BatchHandovers BatchTitleBook BatchIdentityFields BatchAssigned BatchAfterBook
open Surety (Moment)
open WireConsistency (Reading)
variable {I P Q R : Type} [DecidableEq P]
variable (plan : String → Line P Q R) (docs : List String)
  (source : String → BatchRepayments.Payment P) (ids : List String)
  (k : String) (c : Cash P Q R) (q : BatchAssigned.Request P) (reading : Reading)
  (a : Assessment (BatchParagraphs.Input P) Unit) (rs : List Answer) (x : Base I P)
  (z : AssignedSetoff.Result P) (day : Nat)

def raw := book (BatchRepayments.follow plan docs day source ids) plan (BatchWires.unique docs) rs
def ledger := (raw plan docs source ids rs day).map (adjust k (z.ledger.applied q.notice.id))

def final :=
  let vs := raw plan docs source ids rs day
  let zs := ledger plan docs source ids k q rs z day
  let used := z.ledger.applied q.notice.id
  sum Closing.setoff zs = used ∧
  sum Closing.paid zs + used + sum Closing.left zs = sum Row.acquired vs ∧
  sum Closing.paid zs + sum Closing.excess zs +
    sum (BatchRepayments.unlinked plan docs day source) (BatchWires.unique ids) =
      sum (fun i => (source i).amount) (BatchWires.unique ids) ∧
  BatchCash.total x.1.ledger.book =
    BatchCash.total a.history.1 + sum Closing.done zs + sum Closing.left zs ∧
  sum Closing.done zs + sum Closing.left zs + sum (fun r => r.2 .unapplied) rs =
    sum (fun e => e.payment.cash) (events plan (BatchWires.unique docs)) ∧
  ∃ front pre r, BatchWires.unique docs = front ++ [k] ∧ rs = pre ++ [r] ∧
    BatchAfterPayment.settled plan docs source ids k c q z r day

variable (src : BatchTiming.Source P) (cut : Moment) (s : Archive P)
  (req : I → BatchIdentityFields.Request P)

theorem agree (line : plan k = .cash c) (positive : 0 < q.day) (time : q.day ≤ day)
    (w : BatchAssignedBook.result plan docs source ids k c q reading a rs x z src cut s req) :
    final plan docs source ids k c q a rs x z day := by
  obtain ⟨_,front,pre,r,keys,answers,ok⟩ := w.2.1
  subst rs
  have post := BatchAfterPayment.close plan docs source ids k c q reading z r day ok positive time
  obtain ⟨all,received⟩ := BatchRepayments.agree plan docs day source ids src cut reading s req a _ x w.1
  obtain ⟨ev,cap,base,paid,_,money⟩ := all
  let follow := BatchRepayments.follow plan docs day source ids
  let used := z.ledger.applied q.notice.id
  have bound : used ≤ (row follow k r (plan k)).acquired := by
    rw [line]
    exact Nat.le_trans (Nat.le_add_left ..) ok.2.2.2.2.2.1
  obtain ⟨once,limits⟩ := bounded k used plan follow docs _ _ front pre r keys ev bound
  obtain ⟨cash,debt,done⟩ := BatchAfterBook.totals k used _
    (fun v mem => ⟨limits v mem,cap v mem⟩)
  obtain ⟨gross,_,_⟩ := BatchTitleBook.totals _ cap
  rw [once] at debt
  refine ⟨once,debt,?_,?_,?_,front,pre,r,keys,rfl,post⟩
  all_goals simp only [ledger,raw,follow,used] at cash done ⊢
  · rw [cash,← paid,received]
  · rw [Nat.add_assoc,done,← gross,← Nat.add_assoc,base]
  · rw [done,← gross,money]

theorem realizable (valid : scope plan docs source ids k c q reading a)
    (h : (BatchMixedPayments.model src cut reading plan s req docs).admissible a) :
    ∃ ys y u, BatchAssignedBook.result plan docs source ids k c q reading a ys y u src cut s req ∧
      ∀ d, q.day ≤ d → final plan docs source ids k c q a ys y u d := by
  obtain ⟨ys,y,u,w⟩ := BatchAssignedBook.exists_result plan docs source ids k c q reading a src cut s req valid h
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) valid.2.2.1
  exact ⟨ys,y,u,w,fun d time =>
    agree plan docs source ids k c q reading a ys y u d src cut s req valid.2.1 pos time w⟩

theorem repeated (xs ys : List String) (i : String) (prior : i ∈ xs) :
    ledger plan docs source (xs ++ i :: ys) k q rs z day =
      ledger plan docs source (xs ++ ys) k q rs z day := by
  unfold ledger raw BatchRepayments.follow
  rw [BatchStatement.repeat_id xs ys i prior]

end Obligations.Audit.BatchAfterSetoff
