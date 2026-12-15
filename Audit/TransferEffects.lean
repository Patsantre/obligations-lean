import Audit.TransferRevision

namespace Obligations.Audit.TransferArchive
open ClaimTransfer Priority TransferPriority TransferReplay TransferAsOf
open TransferCommon (Outcome)
open Surety (Moment)
variable {P : Type} [DecidableEq P]

theorem balanceOnly (k : Case P) (seen : Moment) (xs : List (DebtorFinding String P)) :
    (record (add k xs []) seen).allocation = (record k seen).allocation := by
  simp only [record,material,add,List.append_nil]
  rfl

theorem riskOnly (k : Case P) (seen : Moment) (xs : List (Knowledge String P)) :
    (record (add k [] xs) seen).balance = (record k seen).balance := by
  simp only [record,material,add,List.append_nil]
  rfl

def claimAt (k : Case P) (o : Outcome P) (q : FormationClaims.Question P) :=
  o.split.share ≠ 0 ∧ q.claimant = o.split.holder ∧
  q.respondent = k.contest.bundle.link.origin.target.debtor ∧ q.requested = .perform o.split.share ∧
  (k.event.apply k.facts).PassesTwoChecks

theorem details (k : Case P) (seen : Moment) (o : Outcome P)
    (got : (record k seen).combined = .ok o) :
    (∃ p, (record k seen).balance = .ok (some p) ∧ p.holder = some o.split.holder ∧
      p.stage = o.split.stage ∧ p.assigned = o.split.share ∧ p.original = o.split.retained ∧
      p.discharged = o.split.discharged ∧ p.finding.any Finding.passes = o.split.passed) ∧
    ∀ q, o.answer q ↔ claimAt k o q := by
  obtain ⟨h,src,w⟩ := (read_iff (material k seen) seen o).mp got
  obtain ⟨p,⟨_,_,_,_,_,_,_,pos,matchP,_,_,_,_,_⟩,split,_,amount,answers⟩ := w.1.1
  have c : h.contest = (material k seen).contest := congrArg TransferCommon.History.contest src
  change position h.contest k.row.time seen = .ok (some p) at pos
  rw [c] at pos
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,holder,_⟩ := matchP
  constructor
  · rw [split]
    exact ⟨p,pos,holder,rfl,rfl,rfl,rfl,rfl⟩
  intro q
  rw [answers,claimAt]
  change o.split.share = h.due at amount
  rw [amount]
  have facts : h.facts = k.facts := congrArg TransferCommon.History.facts src
  have event : h.event = k.event := congrArg TransferCommon.History.event src
  change (h.due ≠ 0 ∧ q.claimant = o.split.holder ∧
    q.respondent = h.contest.bundle.link.origin.target.debtor ∧ q.requested = .perform h.due ∧
    (h.event.apply h.facts).PassesTwoChecks) ↔ _
  rw [c,facts,event]
  rfl

theorem sameDebt (k : Case P) (seen : Moment) (xs : List (Knowledge String P))
    (x y : Outcome P) (old : (record k seen).combined = .ok x)
    (now : (record (add k [] xs) seen).combined = .ok y) :
    x.split = y.split ∧ x.answer = y.answer := by
  obtain ⟨⟨p,a,h,s,n,u,d,f⟩,left⟩ := details k seen x old
  obtain ⟨⟨q,b,i,t,m,v,e,g⟩,right⟩ := details _ _ _ now
  rw [riskOnly] at b
  have eq := Option.some.inj (Except.ok.inj (a.symm.trans b))
  subst q
  have split : x.split = y.split := by
    have holder := Option.some.inj (h.symm.trans i)
    cases x with
    | mk x _ _ =>
      cases y with
      | mk y _ _ =>
        cases x; cases y
        exact (FormationTransfer.Split.mk.injEq ..).mpr
          ⟨s.symm.trans t,holder,n.symm.trans m,u.symm.trans v,d.symm.trans e,f.symm.trans g⟩
  refine ⟨split,?_⟩
  funext request
  apply propext
  rw [left,right,claimAt,claimAt,split]
  rfl

end Obligations.Audit.TransferArchive
