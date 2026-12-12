import Audit.DefenceNoticeWindows
import Audit.AssignedPaymentReview
import Audit.TransferredDefenceConsistency

namespace Obligations.Audit.AssignedPaymentDefences
open ClaimTransfer Consistency AssignedSetoff AssignedPaymentReview

/-- Один набор возможных и подтверждённых доставок для всех возражений
по исходному обязательству. Дата возникновения каждого основания своя. -/
theorem shared_notices [DecidableEq P] (c : Case P) (cut : Surety.Moment)
    (record : Defences.Record String P) (dates : Defences.NoticeDates)
    (read : Defences.originalNoticeDates c.chain cut record = .ok dates) :
    ∃ certain possible : List Surety.Moment, (∀ t ∈ certain, t ∈ possible) ∧
      ∀ arisen, Composition.Witness TransferredDefenceConsistency.model
        ⟨⟨arisen,certain,possible⟩,cut,cut,()⟩ (dates.admits arisen) := by
  obtain ⟨certain,possible,sub,first,last⟩ := Defences.originalDatesWitness _ _ _ _ read
  refine ⟨certain,possible,sub,?_⟩
  intro arisen
  obtain ⟨o,w⟩ := TransferredDefenceConsistency.defence_realizable
    ⟨⟨arisen,certain,possible⟩,cut,cut,()⟩ sub
  have observed := w.2 () () (.answer _) rfl
  change (Defences.NoticeDates.mk (Defences.firstNotice certain) (Defences.firstNotice possible)).admits arisen = o at observed
  have eq : dates = ⟨Defences.firstNotice certain,Defences.firstNotice possible⟩ := by cases dates; simp_all
  rw [eq,observed]
  exact w

/-- Все интервальные ответы по одному делу реализуют зарегистрированную
модель гл. 4 § 5 на общих списках подтверждённых и возможных дат. -/
theorem interval_witness [DecidableEq P] (c : Case P) (cut : Surety.Moment)
    (record : Defences.Record String P) (docs : List Surety.Moment × List Surety.Moment)
    (read : Defences.originalNoticeWindows c.chain cut record = .ok docs) :
    ∃ certain possible : List Surety.Moment, (∀ t ∈ certain, t ∈ possible) ∧
      ∀ g, cut.before g = false →
        Composition.Witness TransferredDefenceConsistency.model ⟨⟨g,certain,possible⟩,cut,cut,()⟩
          (if (DefenceNoticeWindows.realize cut docs.1 docs.2 [g] []).isSome then
             if (DefenceNoticeWindows.realize cut docs.1 docs.2 [] [g]).isSome then .error .delivery else .ok true
           else .ok false) := by
  obtain ⟨dates,ok,_⟩ := Defences.windows_dates c.chain cut record docs read
  obtain ⟨certain,possible,sub,each⟩ := shared_notices c cut record dates ok
  refine ⟨certain,possible,sub,?_⟩
  intro g arose
  obtain ⟨other,same,result⟩ := DefenceNoticeWindows.admits_by_windows c.chain cut g record docs read arose
  rw [ok] at same
  cases same
  rw [← result]
  exact each g

theorem joint [DecidableEq P] (c : Case P) (n : Setoff.Notice P) (cut : Surety.Moment) (amount : Nat)
    (delivery : n.delivered = some cut) (portion : c.chain.base.scope.principal = .amount amount)
    (valid : ClaimTransferConsistency.model.admissible (AssignedOpeningBalance.opening c amount cut))
    (ordinary : c.chain.base.claim.character = .ordinary)
    (state) (snapshot : c.chain.atTime cut = .ok state) (rows) (book : c.chain.base.paymentRows cut = .ok rows)
    (record : Defences.Record String P) (dates : Defences.NoticeDates)
    (read : Defences.originalNoticeDates c.chain cut record = .ok dates)
    (steps) (chain : c.chain.transfersAt cut = .ok steps) (moved : steps.isEmpty = false)
    (title : (steps.getLast?.map (fun s => s.proposal.move.toParty)).getD c.chain.base.claim.creditor = state.account.holder) :
    ∃ verdict certain possible, priorReview c n = .ok verdict ∧ (∀ t ∈ certain, t ∈ possible) ∧
      ∀ (p : Nat × Nat) (g : Defences.Ground String P),
        g.right = c.chain.base.claim.id → g.debtor = c.chain.base.claim.debtor →
        g.fromSeat = .original → g.former = c.chain.base.claim.creditor → g.established = true →
        cut.before g.arisen = false → g.learned = none →
        let answer := dates.admits g.arisen
        let a := state.account
        let docs := AssignedPaymentDocuments.designated c.chain.base.proposal.move.effective rows
        Defences.assess c.chain g a.holder cut record =
          answer.map (fun yes => if yes then .preserved else .laterGround) ∧
        (verdict.admits p ↔
          Composition.Witness TransferredDefenceConsistency.model ⟨⟨g.arisen,certain,possible⟩,cut,cut,()⟩ answer ∧
          Composition.Witness ClaimTransferConsistency.model (AssignedPaymentBalance.statement c amount cut p.1 p.2)
            ⟨a.holder,a.holderBalance,a.retained,a.otherUnapplied,a.discharged⟩ ∧ docs.1 ≤ p.1 ∧ docs.2 ≤ p.2) := by
  obtain ⟨v,computed,payments⟩ := prior_exact c n cut amount delivery portion valid ordinary state snapshot rows book
  obtain ⟨certain,possible,sub,grounds⟩ := shared_notices c cut record dates read
  refine ⟨v,certain,possible,computed,sub,?_⟩
  intro p g right debtor seat former proved arose learned
  refine ⟨?_,⟨fun ok => ⟨grounds _,(payments p).mp ok⟩,fun ok => (payments p).mpr ok.2⟩⟩
  rw [Defences.originalUndiscovered _ _ _ _ _ _ right debtor chain moved title seat former proved arose learned]
  cases h : dates.admits g.arisen <;> simp [read,h,bind,Except.bind,pure,Except.pure,Except.map]

end Obligations.Audit.AssignedPaymentDefences
