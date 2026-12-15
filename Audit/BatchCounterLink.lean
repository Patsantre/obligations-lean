import Audit.BatchCounterSeries

namespace Obligations.Audit.BatchCounterLink
open Consistency Composition BatchTimeline BatchPayments BatchSettlement BatchMixedPayments
open BatchHandovers BatchTitleBook BatchIdentityFields BatchSetoffTrace BatchCounterBands
open BatchCounterSeries
open BatchSetoffSeries (File Case face paymentsTo)
variable {I P Q R : Type} [DecidableEq P]
variable (f : File P Q R) (dir : Directory P) (a : Case P) (rs : List Answer) (x : Base I P)

def item (past : Records P) (used : Nat) (h : Instruction P) (z : AssignedSetoff.Result P) :=
  let v := posting h z
  BatchAssigned.joined f.plan f.docs f.source f.ids f.receipt f.cash
    (request f dir past used h) f.reading a rs x z ∧
  z.holder = f.cash.history.payment.payer ∧
  z.retained + face f = (balances f.cash).first ∧
  z.holderBefore = face f - paymentsTo f h.filing.day ∧
  z.holderRemaining - used = face f - (used + v.row.amount) - paymentsTo f h.filing.day ∧
  SetoffPostingConsistency.volume h.filing.id z.ledger.book.records = 2 * v.row.amount ∧
  (∀ m ∈ v.row.entries, SetoffPostingConsistency.UnitsExcluded z.ledger m) ∧
  (∀ r ∈ carry h z, r ∈ z.ledger.book.records ∧ r.target = h.counter ∧ r.ground = .setoff h.filing.id)

theorem carried (h : Instruction P) (z : AssignedSetoff.Result P) :
    ∀ r ∈ carry h z, r ∈ z.ledger.book.records ∧ r.target = h.counter ∧
      r.ground = .setoff h.filing.id := by
  intro r mem
  simp [carry,List.mem_filter,volume] at mem
  exact mem

theorem single (past : Records P) (used : Nat) (h : Instruction P) (z : AssignedSetoff.Result P)
    (line : f.plan f.receipt = .cash f.cash)
    (j : BatchAssigned.joined f.plan f.docs f.source f.ids f.receipt f.cash
      (request f dir past used h) f.reading a rs x z) :
    BatchSetoffLink.aligned f rs ∧ item f dir a rs x past used h z := by
  obtain ⟨all,front,pre,r,keys,answers,ok⟩ := j
  have ev := all.1.1
  rw [keys,answers] at ev
  let pay := BatchAssigned.payments f.plan f.docs f.source f.ids (request f dir past used h)
  let p := row pay f.receipt r (.cash f.cash)
  have size : p.acquired = face f := BatchSetoffLink.extract f a pay _ front pre r line ev
  have info : BatchSetoffLink.aligned f rs := by
    refine ⟨front,pre,r,keys,answers,fun other => ?_⟩
    rw [line]
    exact size
  refine ⟨info,⟨all,front,pre,r,keys,answers,ok⟩,?_⟩
  obtain ⟨_,who,_,start,parts,_,total,vol,excluded,_⟩ := ok
  let b := (posting h z).row
  have amount : p.repaid + b.amount + z.holderRemaining = p.acquired := parts
  have full : z.retained + p.repaid + b.amount + z.holderRemaining =
      (balances f.cash).first := total
  have paid : p.later = paymentsTo f h.filing.day := rfl
  have rest : z.holderBefore = p.remaining := start
  refine ⟨who,by omega,?_,?_,vol,excluded,carried h z⟩
  · rw [rest,Row.remaining,paid,size]
  · change z.holderRemaining - used = face f - (used+b.amount) - paymentsTo f h.filing.day
    unfold Row.repaid at amount
    omega

def path : Records P → Nat → List (Instruction P) → List (Posting P) → Prop
  | _,_,[],[] => True
  | past,used,h::hs,v::vs =>
    ∃ z, v = posting h z ∧ item f dir a rs x past used h z ∧
      path (carry h z ++ past) (used+v.row.amount) hs vs
  | _,_,_,_ => False

variable (src : BatchTiming.Source P) (cut : Surety.Moment) (s : Archive P)
  (req : I → Request P)

theorem connect (w : Witness (BatchSetoffLink.initial f src cut s req) a (rs,x))
    (past : Records P) (used : Nat) (hs : List (Instruction P)) (vs : List (Posting P))
    (ok : follows f dir a past used hs vs) :
    path f dir a rs x past used hs vs ∧ (hs ≠ [] → BatchSetoffLink.aligned f rs) := by
  induction hs generalizing past used vs with
  | nil =>
    cases vs with
    | nil => exact ⟨trivial,fun h => False.elim (h rfl)⟩
    | cons => contradiction
  | cons h hs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨good,z,run,eq,rest⟩ := ok
      have valid := good.2.2.2.2
      have j := BatchAssigned.agree f.plan f.docs f.source f.ids f.receipt f.cash
        (request f dir past used h) f.reading a rs x z src cut s req valid w run
      obtain ⟨size,step⟩ := single f dir a rs x past used h z valid.2.1 j
      exact ⟨⟨z,eq,step,(ih _ _ _ rest).1⟩,fun _ => size⟩

end Obligations.Audit.BatchCounterLink
