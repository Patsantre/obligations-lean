import Audit.BatchClaimChain

namespace Obligations.Audit.BatchAssigned
open Consistency Composition BatchTimeline BatchPayments BatchSettlement BatchMixedPayments
open BatchHandovers BatchTitleBook BatchIdentityFields
open Surety (Moment)
open WireConsistency (Reading)
variable {I P Q R : Type} [DecidableEq P]

structure Request (P : Type) where
  day : Nat
  currency : String
  letters : List (ClaimTransfer.Notice String P) := []
  proofs : List (ClaimTransfer.TransferProof String P) := []
  awareness : List (ClaimTransfer.Defences.Awareness String P) := []
  other : Discharge.Book String P
  basis : AssignedSetoff.Basis P
  notice : Setoff.Notice P
  early : AssignedSetoff.EarlyScope := .unresolved

def mode : Reading → AssignedSetoff.Reading
  | .sarbash => .sarbash2016
  | .plenum54 => .plenum54

variable (plan : String → Line P Q R) (docs : List String)
  (source : String → BatchRepayments.Payment P) (ids : List String)
  (k : String) (c : Cash P Q R) (q : Request P)

def statement : BatchClaimChain.FileData P :=
  ⟨⟨q.day,0⟩,BatchClaimChain.collect plan docs (q.day-1) source k (BatchWires.unique ids),
    q.letters,q.proofs⟩

def payments := BatchRepayments.follow plan docs (q.day-1) source ids

variable (reading : Reading)
def facts : AssignedBar.Input P Unit :=
  let d := statement plan docs source ids k q
  ⟨⟨BatchClaimChain.price c d q.currency,q.other,q.basis,q.notice,q.awareness⟩,
    d.cut,d.cut,(mode reading,q.early)⟩

def scope (a : Assessment (BatchParagraphs.Input P) Unit) :=
  (∃ front, BatchWires.unique docs = front ++ [k]) ∧ plan k = .cash c ∧
  a.knownThrough.day < q.day ∧
  (∀ n ∈ a.history.2, ∀ t, n.delivered = some t → t.day < c.history.day) ∧
  q.notice.id ∉ a.history.2.map Setoff.Notice.id ∧ q.notice.id ∉ docs ∧ q.notice.id ∉ ids ∧
  (∀ t ∈ a.history.1.duties, t.target ≠ q.notice.active.target) ∧
  0 < ThirdPartyClaims.amount c.history.toFile ∧
  BatchClaimChain.ready c (statement plan docs source ids k q) ∧
  AssignedBar.domain (facts plan docs source ids k c q reading)

private theorem lastRow (check : Ledger P → String → Answer → Line P Q R → Prop)
    (front : List String) (b : Ledger P) (rs : List Answer)
    (h : rows check plan b (front ++ [k]) rs) :
    ∃ pre r, rs = pre ++ [r] ∧ check (updateBook b (events plan front) pre) k r (plan k) := by
  induction front generalizing b rs with
  | nil =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      cases rs with
      | nil => exact ⟨[],r,rfl,h.1⟩
      | cons => exact False.elim h.2
  | cons i front ih =>
    cases rs with
    | nil => contradiction
    | cons x rs =>
      obtain ⟨pre,r,eq,ok⟩ := ih (write b (toEvent (plan i)) x) rs h.2
      exact ⟨x::pre,r,congrArg (x :: ·) eq,ok⟩

variable (a : Assessment (BatchParagraphs.Input P) Unit) (rs : List Answer) (x : Base I P)
  (z : AssignedSetoff.Result P)

def outcome (r : Answer) :=
  let p := row (payments plan docs source ids q) k r (.cash c)
  let used := z.ledger.applied q.notice.id
  Witness (AssignedBar.model P Unit) (facts plan docs source ids k c q reading) z ∧
  z.holder = c.history.payment.payer ∧ z.retained = r.2 (.debt .first) ∧
  z.holderBefore = p.remaining ∧
  p.repaid + used + z.holderRemaining = p.acquired ∧
  p.repaid + used ≤ p.acquired ∧
  z.retained + p.repaid + used + z.holderRemaining = (balances c).first ∧
  SetoffPostingConsistency.volume q.notice.id z.ledger.book.records = 2 * used ∧
  (∀ m ∈ z.ledger.entries, SetoffPostingConsistency.UnitsExcluded z.ledger m) ∧
  (q.notice.active.limitationExpired.atTime ⟨q.day,0⟩ = some true → used = 0)

theorem settle (b : Ledger P) (r : Answer)
    (h : evidence (payments plan docs source ids q) a.history.2 b k r (.cash c))
    (ok : BatchClaimChain.ready c (statement plan docs source ids k q))
    (pos : 0 < ThirdPartyClaims.amount c.history.toFile)
    (date : AssignedBar.delivered (facts plan docs source ids k c q reading))
    (run : AssignedBar.produced (facts plan docs source ids k c q reading) z) :
    outcome plan docs source ids k c q reading z r := by
  obtain ⟨o,w,closed,_⟩ := h
  have acq : o.money.third.acquiredPrincipal = ThirdPartyClaims.amount c.history.toFile :=
    ((Family.witness_iff ..).mp w.1).1.2.2.1
  have positive : 0 < o.money.third.acquiredPrincipal := acq.symm ▸ pos
  let d := statement plan docs source ids k q
  let f := facts plan docs source ids k c q reading
  obtain ⟨state,snapshot,who,left,seller,_⟩ :=
    BatchClaimChain.snapshot c d r o ok closed positive
  obtain ⟨cut,state',delivery,snap,notice,_,_,_,holder,retained,before⟩ :=
    AssignedSetoff.assessed_on f.history.price q.other q.basis q.notice (mode reading)
      q.awareness q.early z run
  have time : cut = d.cut := Option.some.inj (delivery.symm.trans date.1)
  subst cut
  have identical : state' = state := Except.ok.inj (snap.symm.trans snapshot)
  subst state'
  let p := row (payments plan docs source ids q) k r (.cash c)
  have transferred : p.acquired = o.money.third.acquiredPrincipal := w.2.2.2.2.1.symm
  have paid : sum BatchDirectSeries.Deposit.amount d.deposits = p.later :=
    BatchClaimChain.same plan docs (q.day-1) source k (BatchWires.unique ids)
  have start : z.holderBefore = p.remaining := by
    rw [before,left,paid,Row.remaining,transferred]
  have idEq : z.applied = z.ledger.applied q.notice.id := by
    rw [AssignedSetoff.Result.applied,notice]
  have within : z.applied ≤ z.holderBefore := z.withinShare
  have rest : z.holderRemaining = z.holderBefore - z.applied := rfl
  have conserved : p.repaid + z.ledger.applied q.notice.id + z.holderRemaining = p.acquired := by
    rw [← idEq,rest,Row.repaid]
    rw [start,Row.remaining] at within ⊢
    omega
  have sold := retained.trans seller
  have orig : z.retained + p.acquired = (balances c).first := by
    have split := closed.2.1
    have exactPart : o.money.third.acquiredPrincipal = r.1.first := by
      have basis : c.history.basis = .independentUncompensatedInterest :=
        ((ThirdPartyTitle.positive_iff _).mp pos).1.1
      have raw := w.2.2.2.2.1
      simp only [basis,ThirdPartyConsistency.acquired,← w.2.2.2.1] at raw
      have cap := closed.2.2.1
      omega
    rw [sold,transferred]
    omega
  refine ⟨(AssignedBar.witness f z date).mpr run,holder.trans who,sold.trans w.2.2.2.1,
    start,conserved,?_,?_,AssignedBar.volume f z run,AssignedBar.noReuse f z run,?_⟩
  · exact Nat.le.intro conserved
  · rw [Nat.add_assoc,Nat.add_assoc,← Nat.add_assoc p.repaid,conserved,orig]
  · intro expired
    have barred := AssignedBar.barred f z date run expired
    simp [Setoff.Result.applied,barred]


def joined :=
  BatchRepayments.complete plan docs (q.day-1) source ids a rs x ∧
  ∃ front pre r, BatchWires.unique docs = front ++ [k] ∧ rs = pre ++ [r] ∧
    outcome plan docs source ids k c q reading z r

variable (src : BatchTiming.Source P) (cut : Moment) (s : Archive P) (req : I → BatchIdentityFields.Request P)

theorem agree (valid : scope plan docs source ids k c q reading a)
    (w : Witness (BatchMixedPayments.model src cut reading plan s req docs) a (rs,x))
    (run : AssignedBar.produced (facts plan docs source ids k c q reading) z) :
    joined plan docs source ids k c q reading a rs x z := by
  obtain ⟨⟨front,keys⟩,line,_,_,_,_,_,_,pos,ready,date,_⟩ := valid
  have full := BatchRepayments.agree plan docs (q.day-1) source ids src cut reading s req a rs x w
  have ev := full.1.1
  rw [keys] at ev
  obtain ⟨pre,r,rsEq,proof⟩ := lastRow plan k _ front _ rs ev
  rw [line] at proof
  exact ⟨full,front,pre,r,keys,rsEq,settle plan docs source ids k c q reading a z _ r proof ready pos date run⟩

theorem realizable (valid : scope plan docs source ids k c q reading a)
    (h : (BatchMixedPayments.model src cut reading plan s req docs).admissible a) :
    ∃ ys y u, Witness (BatchMixedPayments.model src cut reading plan s req docs) a (ys,y) ∧
      joined plan docs source ids k c q reading a ys y u := by
  obtain ⟨⟨ys,y⟩,w⟩ := BatchMixedPayments.realizable src cut reading plan s req docs a h
  obtain ⟨u,run⟩ := valid.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨ys,y,u,w,agree plan docs source ids k c q reading a ys y u src cut s req valid w run⟩

end Obligations.Audit.BatchAssigned
