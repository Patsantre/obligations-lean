import Audit.TransferKnowledge

/-! Повторная оценка на дату платежа. Остаток выводится из спорной выписки
с учётом даты получения доказательств, без подстановки более поздних оплат. -/
namespace Obligations.Audit.TransferAsOf
open ClaimTransfer Priority FormationTransfer TransferPriority TransferDelta
open TransferCommon (History Outcome)
open Surety (Moment)
open Consistency Composition
variable {P : Type} [DecidableEq P]

def position (c : Contest P) (cut seen : Moment) :=
  (race c).positionAt cut seen c.evidence

def risk (c : Contest P) (w : Wire P) (cut seen : Moment) : Except Problem (Option (Risk String P)) :=
  match raw c cut with
  | .error e => .error (.ledger e)
  | .ok ws => if ws.find? (fun v => v.id == w.id) = some w then
      (race c).riskAt w.id c.facts c.through cut seen
    else .error .receipt

def splitFor (p : Standing P) (g : Title P) : Split P :=
  ⟨p.stage,g.recipient,p.assigned,p.original,p.discharged,p.finding.any Finding.passes⟩

def stage (c : Contest P) (cut seen : Moment) :=
  let l := c.bundle.link
  l.terms.deal.stage (right l.origin l.terms) l.terms.entries.register cut seen

def qualifies (h : History P) (cut seen : Moment) (p : Standing P) (x : Risk String P) :=
  let c := h.contest
  let l := c.bundle.link
  seen.before cut = false ∧ h.row.time = cut ∧
  (∃ ws, raw c cut = .ok ws ∧ h.row ∈ ws) ∧
  Formation.assess l.origin cut seen = some true ∧ ready l.origin l.terms seen = true ∧
  TransferPriority.history c h.row seen = some h.input ∧
  leads h.input.first h.input.laterGrants ∧
  position c cut seen = .ok (some p) ∧
  agreesAt c cut h.input.first (splitFor p h.input.first) p ∧
  p.assigned = h.due ∧ p.assigned + p.discharged = l.origin.principal ∧
  stage c cut seen = .ok p.stage ∧
  risk c h.row cut seen = .ok (some x) ∧ TransferRisk.assess h.input cut seen = .ok (some x)

def test (h : History P) (cut seen : Moment) :=
  let c := h.contest
  let l := c.bundle.link
  !(seen.before cut) && decide (h.row.time = cut) &&
    (success (raw c cut) fun ws => decide (h.row ∈ ws)) &&
    decide (Formation.assess l.origin cut seen = some true) && ready l.origin l.terms seen &&
    (TransferPriority.history c h.row seen).any (fun i =>
      decide (i.right = h.input.right ∧ i.assignor = h.input.assignor ∧ i.payment = h.input.payment ∧
        i.first = h.input.first ∧ i.laterGrants = h.input.laterGrants ∧ i.facts = h.input.facts ∧
        i.complete = h.input.complete)) &&
    earlier h.input.first h.input.laterGrants &&
    (success (position c cut seen) fun pos => pos.any fun p =>
      matchesAt c cut h.input.first (splitFor p h.input.first) p &&
      decide (p.assigned = h.due) && decide (p.assigned + p.discharged = l.origin.principal) &&
      success (stage c cut seen) (fun s => decide (s = p.stage))) &&
    (success (risk c h.row cut seen) fun rx => rx.any fun x =>
      success (TransferRisk.assess h.input cut seen) (fun y => decide (y = some x)))

private theorem input_iff (i j : TransferRisk.History P) :
    (i.right = j.right ∧ i.assignor = j.assignor ∧ i.payment = j.payment ∧
      i.first = j.first ∧ i.laterGrants = j.laterGrants ∧ i.facts = j.facts ∧
      i.complete = j.complete) ↔ i = j := by cases i; cases j; simp

def valid (a : Assessment (History P) Unit) :=
  ∃ p x, qualifies a.history a.cut a.knownThrough p x

theorem test_iff (h : History P) (cut seen : Moment) :
    test h cut seen = true ↔ valid ⟨h,cut,seen,()⟩ := by
  have neg (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  simp only [test,valid,qualifies,Bool.and_eq_true,neg,decide_eq_true_eq,ok_iff,some_iff,
    input_iff,earlier_iff,TransferPriority.matches_iff,and_assoc]
  constructor
  · rintro ⟨a,b,c,d,e,⟨_,f,rfl⟩,g,⟨_,i,p,rfl,j,k,l,_,m,rfl⟩,_,n,x,rfl,_,o,rfl⟩
    exact ⟨p,x,a,b,c,d,e,f,g,i,j,k,l,m,n,o⟩
  rintro ⟨p,x,a,b,c,d,e,f,g,i,j,k,l,m,n,o⟩
  exact ⟨a,b,c,d,e,⟨_,f,rfl⟩,g,⟨_,i,p,rfl,j,k,l,_,m,rfl⟩,_,n,x,rfl,_,o,rfl⟩

def connected (a : Assessment (History P) Unit) (o : Outcome P) :=
  let h := a.history
  ∃ p, qualifies h a.cut a.knownThrough p o.risk ∧ o.split = splitFor p h.input.first ∧
    o.split.holder = o.risk.earlier.recipient ∧ o.split.share = h.due ∧
    (∀ q, o.answer q ↔ h.due ≠ 0 ∧ q.claimant = o.split.holder ∧
      q.respondent = h.contest.bundle.link.origin.target.debtor ∧ q.requested = .perform h.due ∧
      (h.event.apply h.facts).PassesTwoChecks)

def model (P : Type) [DecidableEq P] :=
  Family.model (TransferCommon.apps P).atParagraph valid connected

end Obligations.Audit.TransferAsOf
