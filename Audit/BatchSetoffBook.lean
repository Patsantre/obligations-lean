import Audit.BatchSetoffLink

namespace Obligations.Audit.BatchSetoffBook
open Consistency Composition BatchTimeline BatchPayments BatchSettlement BatchMixedPayments
open BatchHandovers BatchTitleBook BatchIdentityFields BatchSetoffSeries BatchSetoffTrace
open BatchAfterBook BatchSetoffDates
variable {I P Q R : Type} [DecidableEq P]
variable (f : File P Q R) (a : Case P) (hs : List Filing)
  (rs : List Answer) (x : Base I P) (bs : List Block) (d : Nat)

def raw := BatchAfterSetoff.raw f.plan f.docs f.source f.ids rs d
def ledger := (raw f rs d).map (adjust f.receipt (applied d bs))

def balance :=
  let vs := raw f rs d
  let zs := ledger f rs bs d
  sum Closing.setoff zs = applied d bs ∧
  sum Closing.paid zs + applied d bs + sum Closing.left zs = sum Row.acquired vs ∧
  sum Closing.paid zs + sum Closing.excess zs +
    sum (BatchRepayments.unlinked f.plan f.docs d f.source) (BatchWires.unique f.ids) =
      sum (fun i => (f.source i).amount) (BatchWires.unique f.ids) ∧
  BatchCash.total x.1.ledger.book =
    BatchCash.total a.history.1 + sum Closing.done zs + sum Closing.left zs ∧
  sum Closing.done zs + sum Closing.left zs + sum (fun r => r.2 .unapplied) rs =
    sum (fun e => e.payment.cash) (events f.plan (BatchWires.unique f.docs))

variable (src : BatchTiming.Source P) (cut : Surety.Moment) (s : Archive P)
  (req : I → Request P)

theorem atDay (w : Witness (BatchSetoffLink.initial f src cut s req) a (rs,x))
    (size : BatchSetoffLink.aligned f rs) (cap : sum Block.amount bs ≤ face f) :
    balance f a rs x bs d := by
  obtain ⟨front,pre,r,keys,answers,share⟩ := size
  subst rs
  obtain ⟨all,received⟩ := BatchRepayments.agree f.plan f.docs d f.source f.ids src cut
    f.reading s req a _ x w
  obtain ⟨ev,limit,base,original,_,money⟩ := all
  let pay := BatchRepayments.follow f.plan f.docs d f.source f.ids
  have bound : applied d bs ≤ (row pay f.receipt r (f.plan f.receipt)).acquired :=
    (share pay).symm ▸ (Nat.le_trans (upper d bs) cap)
  obtain ⟨once,limits⟩ := bounded f.receipt (applied d bs) f.plan pay f.docs _ _ front pre r keys ev bound
  obtain ⟨cash,debt,done⟩ := BatchAfterBook.totals f.receipt (applied d bs) _
    (fun v mem => ⟨limits v mem,limit v mem⟩)
  obtain ⟨gross,_,_⟩ := BatchTitleBook.totals _ limit
  rw [once] at debt
  refine ⟨once,debt,?_,?_,?_⟩
  all_goals simp only [ledger,raw,BatchAfterSetoff.raw,pay] at cash done ⊢
  · rw [cash,← original,received]
  · rw [Nat.add_assoc,done,← gross,← Nat.add_assoc,base]
  · rw [done,← gross,money]

def result :=
  Witness (BatchSetoffLink.initial f src cut s req) a (rs,x) ∧
  replay f 0 hs = some bs ∧ BatchSetoffLink.path f a rs x 0 hs bs ∧
  checked (paymentsTo f) (active f) (face f) 0 0 bs ∧
  sum Block.amount bs ≤ active f ∧ sum Block.amount bs ≤ face f ∧
  (∀ side u, Setoff.Match.unitCount (journal bs) side u ≤ 1) ∧
  (∀ day, a.knownThrough.day ≤ day → balance f a rs x bs day) ∧
  ∀ i j, i ≤ j →
    paid (paymentsTo f) (face f) bs i ≤ paid (paymentsTo f) (face f) bs j ∧
    left (paymentsTo f) (face f) bs j ≤ left (paymentsTo f) (face f) bs i ∧
    over (paymentsTo f) (face f) bs i ≤ over (paymentsTo f) (face f) bs j ∧
    left (paymentsTo f) (face f) bs i - left (paymentsTo f) (face f) bs j =
      (applied j bs - applied i bs) +
      (paid (paymentsTo f) (face f) bs j - paid (paymentsTo f) (face f) bs i) ∧
    paid (paymentsTo f) (face f) bs j + applied j bs + left (paymentsTo f) (face f) bs j = face f

theorem realize (nonempty : hs ≠ []) (ok : domain f a hs)
    (w : Witness (BatchSetoffLink.initial f src cut s req) a (rs,x)) :
    ∃ ys, result f a hs rs x ys src cut s req := by
  obtain ⟨_,_,ys,run,good,audit⟩ := ok
  obtain ⟨link,aligned⟩ := BatchSetoffLink.connect f a rs x src cut s req w 0 hs ys run good
  obtain ⟨one,two,units⟩ := safe _ _ _ (BatchSetoffSeries.monotone f) 0 0 ys
    (Nat.zero_le _) (Nat.zero_le _) audit
  rw [Nat.zero_add] at one two
  exact ⟨ys,w,run,link,audit,one,two,fun side u => (units side u).1,
    fun day _ => atDay f a rs x ys day src cut s req w (aligned nonempty) two,
    dates _ _ _ ys (BatchSetoffSeries.monotone f) audit⟩

theorem realizable (nonempty : hs ≠ []) (ok : domain f a hs)
    (h : (BatchSetoffLink.initial f src cut s req).admissible a) :
    ∃ rs' x' ys, result f a hs rs' x' ys src cut s req := by
  obtain ⟨⟨answers,out⟩,w⟩ := BatchMixedPayments.realizable src cut f.reading f.plan s req f.docs a h
  exact ⟨answers,out,realize f a hs answers out src cut s req nonempty ok w⟩

theorem unique (other : List Answer) (y : Base I P) (zs : List Block)
    (one : result f a hs rs x bs src cut s req)
    (two : result f a hs other y zs src cut s req) :
    (rs,x,bs) = (other,y,zs) := by
  have eq := BatchMixedPayments.determined src cut f.reading f.plan s req f.docs a _ _ one.1 two.1
  obtain ⟨r,o⟩ := Prod.mk.inj eq
  rw [r,o,Option.some.inj (one.2.1.symm.trans two.2.1)]

end Obligations.Audit.BatchSetoffBook
