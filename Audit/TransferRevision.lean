import Audit.TransferArchive

namespace Obligations.Audit.TransferArchive
open ClaimTransfer Priority TransferPriority TransferReplay TransferAsOf
open Surety (Moment)
open TransferKnowledge (flag)
variable {P : Type} [DecidableEq P]

def actor (k : Case P) (r : Risk String P) (seller : Bool) :=
  if seller then k.contest.bundle.link.origin.target.creditor else r.paidTo

def relevant (k : Case P) (r : Risk String P) (seller : Bool) (f : Knowledge String P) :=
  f.right = k.contest.bundle.link.origin.target.duty ∧ f.firstDeal = r.earlier.deal ∧
  f.actor = actor k r seller ∧ k.row.time.before f.fromTime = false

theorem allocationOf (k : Case P) (seen : Moment) (o : TransferCommon.Outcome P)
    (got : (record k seen).combined = .ok o) :
    (record k seen).allocation = .ok (some o.risk) ∧
    ∃ p, (record k seen).balance = .ok (some p) ∧ p.assigned = o.split.share ∧
      p.assigned + p.discharged = k.contest.bundle.link.origin.principal := by
  obtain ⟨h,src,w⟩ := (read_iff (material k seen) seen o).mp got
  obtain ⟨p,⟨_,_,_,_,_,_,_,pos,_,_,total,_,rx,_⟩,split,_⟩ := w.1.1
  have c : h.contest = (material k seen).contest := congrArg TransferCommon.History.contest src
  have r : h.row = (material k seen).row := congrArg TransferCommon.History.row src
  change position h.contest k.row.time seen = .ok (some p) at pos
  change risk h.contest h.row k.row.time seen = .ok (some o.risk) at rx
  change p.assigned + p.discharged = h.contest.bundle.link.origin.principal at total
  rw [c,r] at rx
  rw [c] at pos total
  exact ⟨rx,p,pos,by rw [split]; rfl,total⟩

private theorem payment (k : Case P) (seen : Moment) (order : Order String P)
    (p : Payment P String) (r : Risk String P) (seller : Bool)
    (ok : order.paymentRisk k.contest.bundle.link.origin.target.duty
      k.contest.bundle.link.origin.target.creditor p k.row.time (material k seen).contest.facts
      k.contest.through seen = .ok (some r)) :
    flag r seller = true ↔ ∃ f ∈ k.contest.facts, relevant k r seller f ∧ seen.before f.provedOn = false := by
  cases order with
  | mk first later =>
    cases first with
    | none => simp [Order.paymentRisk,pure,Except.pure] at ok
    | some g =>
      let h : TransferRisk.History P := ⟨k.contest.bundle.link.origin.target.duty,
        k.contest.bundle.link.origin.target.creditor,p,g,later,(material k seen).contest.facts,k.contest.through⟩
      obtain ⟨_,win,recv,_⟩ := TransferRisk.registered h _ _ _ ok
      rw [TransferKnowledge.flag_iff h _ _ _ ok]
      have who : actor k r seller = TransferKnowledge.party h seller := by
        cases seller <;> simp [actor,TransferKnowledge.party,recv,h]
      unfold relevant
      rw [win,who]
      constructor
      · rintro ⟨f,m,a,b,c,d,e⟩
        exact ⟨f,(List.mem_filter.mp m).1,⟨a,b,c,d⟩,e⟩
      rintro ⟨f,m,⟨a,b,c,d⟩,e⟩
      exact ⟨f,List.mem_filter.mpr ⟨m,by simp [e]⟩,a,b,c,d,e⟩

theorem bears_iff (k : Case P) (seen : Moment) (r : Risk String P) (seller : Bool)
    (got : (record k seen).allocation = .ok (some r)) :
    flag r seller = true ↔ ∃ f ∈ k.contest.facts, relevant k r seller f ∧ seen.before f.provedOn = false := by
  let c := (material k seen).contest
  change risk c k.row k.row.time seen = .ok (some r) at got
  unfold risk at got
  split at got
  · contradiction
  rename_i ws rows
  split at got <;> try contradiction
  rename_i mem
  change rowsThrough (race c).right.claim.id (race c).right.available k.row.time
    (race c).history.payments true = .ok ws at rows
  change (race c).riskAt k.row.id c.facts c.through k.row.time seen = .ok (some r) at got
  simp only [Race.riskAt,rows,mem,bind,Except.bind,Except.mapError,pure,Except.pure] at got
  split at got
  · contradiction
  split at got <;> try cases got
  all_goals
    split at got <;> try cases got
    split at got <;> try cases got
    split at got <;> try cases got
    exact payment k seen _ _ r seller got

theorem revision (k : Case P) (a b : Moment) (x y : Risk String P)
    (ordered : b.before a = false)
    (old : (record k a).allocation = .ok (some x))
    (now : (record k b).allocation = .ok (some y))
    (same : x.earlier.deal = y.earlier.deal) (paid : x.paidTo = y.paidTo) (seller : Bool) :
    flag y seller = true ↔ flag x seller = true ∨
      ∃ f ∈ k.contest.facts, relevant k y seller f ∧ a.before f.provedOn = true ∧
        b.before f.provedOn = false := by
  have stable (f) : relevant k x seller f = relevant k y seller f := by
    unfold relevant actor
    rw [same,paid]
  rw [bears_iff _ _ _ _ old,bears_iff _ _ _ _ now]
  simp only [stable]
  constructor
  · rintro ⟨f,m,g,t⟩
    cases e : a.before f.provedOn with
    | false => exact .inl ⟨f,m,g,e⟩
    | true => exact .inr ⟨f,m,g,e,t⟩
  rintro (⟨f,m,g,t⟩|⟨f,m,g,_,t⟩)
  · refine ⟨f,m,g,?_⟩
    simp [Moment.before] at t ordered ⊢
    omega
  exact ⟨f,m,g,t⟩

end Obligations.Audit.TransferArchive
