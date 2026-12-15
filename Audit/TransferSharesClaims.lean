import Audit.TransferSharesVerdict

namespace Obligations.Audit.TransferSharesJoint
open ClaimTransfer Priority TransferPriority TransferRun TransferReplay TransferDelta
open TransferShares
open TransferContinuation (Plan Result chain)
open Surety (Moment)
open Consistency Composition
variable {P : Type} [DecidableEq P]

variable (h : History P) (o : Output P)

theorem demand_iff (ok : certified h o) (who : P) (q : FormationClaims.Question P) :
    o.demand who q ↔ amount h.book.result who ≠ 0 ∧ q.claimant = who ∧
      q.respondent = h.src.contest.bundle.link.origin.target.debtor ∧
      q.requested = .perform (amount h.book.result who) ∧
      ((h.event who).apply (h.defence who)).PassesTwoChecks := by
  obtain ⟨_,w⟩ := ok
  rw [model,DatedRegistry.exact,ParagraphSources.Applications.dated_iff] at w
  rw [w.1.2.1]
  rfl

theorem sameCreditor (r : Result P) (eq : r.seller = r.holder) :
    amount r r.seller = r.retained + r.acquired := by simp [amount,eq]

theorem twoCreditors (r : Result P) (x y : P) (ne : x ≠ y) :
    amount r x + amount r y ≤ r.retained + r.acquired := by
  unfold amount
  by_cases a : r.seller = x <;> by_cases b : r.holder = x <;>
    by_cases c : r.seller = y <;> by_cases d : r.holder = y <;> simp_all <;> omega

theorem demandsBound (ok : certified h o) (x y : P) (ne : x ≠ y)
    (qx qy : FormationClaims.Question P) (nx ny : Nat)
    (left : o.demand x qx) (right : o.demand y qy)
    (a : qx.requested = .perform nx) (b : qy.requested = .perform ny) :
    nx + ny + h.book.result.performance + h.book.result.identity =
      h.src.contest.bundle.link.origin.principal := by
  obtain ⟨nz,_,_,e,_⟩ := (demand_iff h o ok x qx).mp left
  obtain ⟨pos,_,_,f,_⟩ := (demand_iff h o ok y qy).mp right
  have ex := Content.perform.inj (a.symm.trans e)
  have ey := Content.perform.inj (b.symm.trans f)
  have sum := (TransferShares.conserved _ _ _ _ _ _ ok.1).1
  rw [ex,ey]
  have owners (z : P) (n : amount h.book.result z ≠ 0) :
      h.book.result.seller = z ∨ h.book.result.holder = z := by
    by_cases c : h.book.result.seller = z
    · exact Or.inl c
    by_cases d : h.book.result.holder = z
    · exact Or.inr d
    simp [amount,c,d] at n
  rcases owners x nz with l|l <;> rcases owners y pos with r|r
  · exact False.elim (ne (l.symm.trans r))
  · simpa [amount,l,r,ne,Ne.symm ne] using sum
  · simpa [amount,l,r,ne,Ne.symm ne,Nat.add_comm] using sum
  exact False.elim (ne (l.symm.trans r))

theorem stableRisk (other : History P) (u : Output P)
    (left : certified h o) (right : certified other u)
    (src : h.src = other.src) (time : h.seen = other.seen)
    (cut : h.stop = other.stop) (p : h.plan = other.plan) :
    rows h = rows other ∧ ∀ v ∈ rows h, o.assessment v = u.assessment v := by
  obtain ⟨_,_,_,x,_⟩ := (TransferShares.exact ..).mp left.1
  obtain ⟨_,_,_,y,_⟩ := (TransferShares.exact ..).mp right.1
  rw [src,time,cut,p] at x
  have same := Except.ok.inj (x.symm.trans y)
  have eq : rows h = rows other := by
    simp only [rows,series,src,time,cut,p,same]
  refine ⟨eq,?_⟩
  intro v m
  have identical : risk h v = risk other v := by simp only [risk,input,src,time,same]
  have a := left.2
  have b := right.2
  rw [model,DatedRegistry.exact,ParagraphSources.Applications.dated_iff] at a b
  have l : risk h v = .ok (some (o.assessment v)) := (a.1.2.2 v m).1
  have r : risk other v = .ok (some (u.assessment v)) := (b.1.2.2 v (eq ▸ m)).1
  exact Option.some.inj (Except.ok.inj (l.symm.trans (identical.trans r)))

end Obligations.Audit.TransferSharesJoint
