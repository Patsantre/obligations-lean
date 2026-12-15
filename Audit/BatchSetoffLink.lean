import Audit.BatchSetoffSeries
import Audit.BatchSetoffDates

namespace Obligations.Audit.BatchSetoffLink
open Consistency Composition BatchTimeline BatchPayments BatchSettlement BatchMixedPayments
open BatchHandovers BatchTitleBook BatchIdentityFields BatchSetoffSeries BatchSetoffTrace
variable {I P Q R : Type} [DecidableEq P]
variable (f : File P Q R) (a : Case P) (rs : List Answer) (x : Base I P)

theorem extract (pay : String → List Nat) (b : Ledger P) (front : List String)
    (pre : List Answer) (r : Answer) (line : f.plan f.receipt = .cash f.cash)
    (h : rows (evidence pay a.history.2) f.plan b (front ++ [f.receipt]) (pre ++ [r])) :
    (row pay f.receipt r (.cash f.cash)).acquired = face f := by
  induction front generalizing b pre with
  | nil =>
    cases pre with
    | nil =>
      have item : evidence pay a.history.2 b f.receipt r (f.plan f.receipt) := h.1
      rw [line] at item
      obtain ⟨o,w,_⟩ := item
      exact w.2.2.2.2.1.symm.trans (((Family.witness_iff ..).mp w.1).1.2.2.1)
    | cons t ts => cases ts <;> exact False.elim h.2
  | cons i front ih =>
    cases pre with
    | nil => cases front <;> exact False.elim h.2
    | cons t ts => exact ih _ ts h.2

def aligned :=
  ∃ front pre r, BatchWires.unique f.docs = front ++ [f.receipt] ∧ rs = pre ++ [r] ∧
    ∀ pay, (row pay f.receipt r (f.plan f.receipt)).acquired = face f

def linked (used : Nat) (h : Filing) (b : Block) :=
  let q := request f used h
  ∃ z, block h z = b ∧
    BatchAssigned.joined f.plan f.docs f.source f.ids f.receipt f.cash q f.reading a rs x z ∧
    z.holder = f.cash.history.payment.payer ∧
    z.retained + face f = (balances f.cash).first ∧
    z.holderBefore = face f - paymentsTo f h.day ∧
    z.holderRemaining - used = face f - (used + b.amount) - paymentsTo f h.day ∧
    SetoffPostingConsistency.volume h.id z.ledger.book.records = 2 * b.amount

theorem single (used : Nat) (h : Filing) (z : AssignedSetoff.Result P)
    (line : f.plan f.receipt = .cash f.cash)
    (j : BatchAssigned.joined f.plan f.docs f.source f.ids f.receipt f.cash
      (request f used h) f.reading a rs x z) :
    aligned f rs ∧ linked f a rs x used h (block h z) := by
  obtain ⟨all,front,pre,r,keys,answers,ok⟩ := j
  have ev := all.1.1
  rw [keys,answers] at ev
  let pay := BatchAssigned.payments f.plan f.docs f.source f.ids (request f used h)
  let p := row pay f.receipt r (.cash f.cash)
  have size : p.acquired = face f := extract f a pay _ front pre r line ev
  have info : aligned f rs := by
    refine ⟨front,pre,r,keys,answers,fun other => ?_⟩
    rw [line]
    exact size
  refine ⟨info,z,rfl,⟨all,front,pre,r,keys,answers,ok⟩,?_⟩
  obtain ⟨_,who,_,start,parts,_,total,vol,_⟩ := ok
  have amount : p.repaid + (block h z).amount + z.holderRemaining = p.acquired := parts
  have full : z.retained + p.repaid + (block h z).amount + z.holderRemaining =
      (balances f.cash).first := total
  have paid : p.later = paymentsTo f h.day := rfl
  have rest : z.holderBefore = p.remaining := start
  refine ⟨who,by omega,?_,?_,vol⟩
  · rw [rest,Row.remaining,paid,size]
  · unfold Row.repaid at amount
    omega

def path : Nat → List Filing → List Block → Prop
  | _,[],[] => True
  | used,h::hs,b::bs => linked f a rs x used h b ∧ path (used+b.amount) hs bs
  | _,_,_ => False

variable (src : BatchTiming.Source P) (cut : Surety.Moment) (s : Archive P)
  (req : I → Request P)

def initial := BatchMixedPayments.model src cut f.reading f.plan s req f.docs

theorem connect (w : Witness (initial f src cut s req) a (rs,x))
    (used : Nat) (hs : List Filing) (bs : List Block)
    (run : replay f used hs = some bs) (ok : valid f a used hs bs) :
    path f a rs x used hs bs ∧ (hs ≠ [] → aligned f rs) := by
  induction hs generalizing used bs with
  | nil =>
    cases bs with
    | nil => exact ⟨trivial,fun h => False.elim (h rfl)⟩
    | cons => contradiction
  | cons h hs ih =>
    obtain ⟨z,tail,produced,eq,rest⟩ := unpack f used h hs bs run
    subst bs
    have j := BatchAssigned.agree f.plan f.docs f.source f.ids f.receipt f.cash (request f used h)
      f.reading a rs x z src cut s req ok.1 w produced
    obtain ⟨size,step⟩ := single f a rs x used h z ok.1.2.1 j
    exact ⟨⟨step,(ih _ _ rest ok.2).1⟩,fun _ => size⟩

end Obligations.Audit.BatchSetoffLink
