import Audit.AssumedSetoffEvidence

namespace Obligations.Audit.AssumedSetoffPartialReview
open Consistency DebtAssumption Setoff AssumedForeignSetoff AssumedSetoffEvidence

/-- Оба расчёта читают исходные документы независимо, в том числе когда
проверке перевода не хватает доказательства. -/
def review [DecidableEq P] [DecidableEq I] (h : AssumedForeignSetoff.File P I) (cut known : Surety.Moment) :=
  (assess h cut known,evaluate h.book [h.notice] known)

variable [DecidableEq P] [DecidableEq I]

theorem partial_result (h : AssumedForeignSetoff.File P I) (cut known : Surety.Moment)
    (owner : h.defence.counter.creditor = h.defence.file.agreement.ref.original)
    (different : h.defence.file.agreement.ref.original ≠ h.defence.file.agreement.ref.incoming)
    (targets : h.notice.active.target.duty = h.defence.counter.id ∧
      h.notice.active.target.creditor = h.defence.counter.creditor ∧
      h.notice.active.target.debtor = h.defence.counter.debtor ∧ h.notice.passive.target =
        ⟨h.defence.file.agreement.ref.contract,h.defence.file.agreement.ref.debt,
         h.defence.file.agreement.ref.incoming,h.defence.file.agreement.ref.creditor⟩) :
    let result := review h cut known
    ∃ r, result.2 = .ok r ∧ r.entries = [] ∧
      Composition.Witness (SetoffPostingConsistency.model P) ⟨(h.book,[h.notice]),cut,known,()⟩ r ∧
      match result.1 with
      | .error e => h.defence.file.atTime cut known = .error e
      | .ok none => ∃ s d, h.defence.file.atTime cut known = .ok (s,d) ∧
          (d.mode ≠ .replacement ∨ d.effective = none)
      | .ok (some dated) => ∃ x, Composition.Witness (registeredCase P I) ⟨dated,cut,known,()⟩ (x,r) ∧
          x.2 = (dated.defence.state.account.remaining,h.defence.counter.quantity) := by
  have diff : h.notice.active.target.creditor ≠ h.notice.passive.target.debtor := by
    rw [targets.2.1,owner,targets.2.2.2]
    exact different
  obtain ⟨r,posted,empty,wr⟩ := foreign_posting h.book h.notice cut known diff
  refine ⟨r,posted,empty,wr,?_⟩
  dsimp only [review]
  cases result : assess h cut known with
  | error e => exact (missing h cut known e).mp result
  | ok opt => cases opt with
    | none => exact (outside_replacement h cut known).mp result
    | some dated =>
      unfold assess at result
      cases run : h.defence.file.atTime cut known with
      | error e => simp [run,bind,Except.bind] at result
      | ok pair =>
        obtain ⟨s,d⟩ := pair
        cases date : d.effective with
        | none =>
          cases dmode : d.mode <;> simp [run,dmode,date,bind,Except.bind,pure,Except.pure] at result
        | some start =>
          by_cases mode : d.mode = .replacement
          · simp [run,mode,date,bind,Except.bind,pure,Except.pure] at result
            subst dated
            obtain ⟨⟨x,ledger⟩,w⟩ := joint ⟨_,cut,known,()⟩
              (show domain ⟨{h with defence := {h.defence with state := s,decision := d,start := start}},cut,known,()⟩ from
                ⟨⟨run,mode,date,different,owner⟩,targets⟩)
            have same := w.1.2.2.1
            change evaluate h.book [h.notice] known = .ok ledger at same
            cases Except.ok.inj (same.symm.trans posted)
            exact ⟨x,w,w.1.1.2⟩
          · simp [run,mode,date,bind,Except.bind,pure,Except.pure] at result

/-- Принадлежность требования проверяется по сторонам исходного дела.
При добавлении второго заявления учитываются и предыдущие проводки
пересматриваемого заявления. -/
theorem review_with_second (h : AssumedForeignSetoff.File P I) (second : Notice P)
    (known delivered : Surety.Moment) (different : h.notice.active.target.creditor ≠ h.notice.passive.target.debtor)
    (distinct : h.notice.id ≠ second.id) (arrival : second.delivered = some delivered)
    (visible : known.before delivered = false) :
    let clean := sourceBook h.book [h.notice.id]
    evaluate h.book [h.notice,second] known = evaluate clean [second] known ∧
      evaluate h.book [second,h.notice] known = evaluate clean [second] known := by
  apply barred_with_delivered _ _ _ _ _ _ distinct arrival visible
  exact AssumedForeignSetoff.parties_barred _ _ different

/-- В деле о замене должника возражения и результаты пересчёта допускают
совместное решение. Успех расчёта второго заявления проверяется на книге
после снятия прежних проводок по первому заявлению. -/
theorem batch_witness (h : AssumedForeignSetoff.File P I) (second : Notice P)
    (cut known delivered : Surety.Moment) (valid : domain ⟨h,cut,known,()⟩)
    (distinct : h.notice.id ≠ second.id) (arrival : second.delivered = some delivered)
    (visible : known.before delivered = false) (r : Result P)
    (run : evaluate (sourceBook h.book [h.notice.id]) [second] known = .ok r) :
    ∃ x first, Composition.Witness (registeredCase P I) ⟨h,cut,known,()⟩ (x,first) ∧
      x.2 = (h.defence.state.account.remaining,h.defence.counter.quantity) ∧
      first.entries = [] ∧
      Composition.Witness (SetoffPostingConsistency.model P)
        ⟨(h.book,[h.notice,second]),cut,known,()⟩ r ∧
      Composition.Witness (SetoffPostingConsistency.model P)
        ⟨(h.book,[second,h.notice]),cut,known,()⟩ r := by
  obtain ⟨⟨x,first⟩,w⟩ := joint ⟨h,cut,known,()⟩ valid
  obtain ⟨defence,_,owner,_,passive⟩ := valid
  have old := defence.2.2.2.2
  change h.defence.counter.creditor = h.defence.file.agreement.ref.original at old
  have diff : h.notice.active.target.creditor ≠ h.notice.passive.target.debtor := by
    rw [owner,old,passive]
    exact defence.2.2.2.1
  obtain ⟨forward,reverse⟩ := review_with_second h second known delivered diff distinct arrival visible
  exact ⟨x,first,w,w.1.1.2,w.1.2.2.2.1,
    SetoffPostingConsistency.posting_witness _ (forward.trans run),
    SetoffPostingConsistency.posting_witness _ (reverse.trans run)⟩

/-- Один исход для соглашения, возражений и проводок на каждой дате
пересмотра, включая периоды до доставки второго заявления. -/
theorem agreement_batch (a : Assessment (AgreementFile P I) Unit)
    (second : Notice P) (distinct : a.history.notice.id ≠ second.id)
    (valid : (agreementCase P I).admissible a) (r : Result P)
    (run : evaluate (sourceBook a.history.book [a.history.notice.id]) [second] a.knownThrough = .ok r) :
    ∃ o, Composition.Witness (agreementCase P I) a o ∧ o.1.finding = .transferred ∧
      a.cut.before a.history.defence.start = false ∧
      Composition.Witness (SetoffPostingConsistency.model P)
        ⟨(a.history.book,[a.history.notice,second]),a.cut,a.knownThrough,()⟩ r ∧
      Composition.Witness (SetoffPostingConsistency.model P)
        ⟨(a.history.book,[second,a.history.notice]),a.cut,a.knownThrough,()⟩ r := by
  obtain ⟨o,w⟩ := agreement_joint a valid
  obtain ⟨transferred,reached,_⟩ := replacement_at_cut a w
  obtain ⟨defence,_,owner,_,passive⟩ := valid.2
  have old := defence.2.2.2.2
  change a.history.defence.counter.creditor = a.history.defence.file.agreement.ref.original at old
  have diff : a.history.notice.active.target.creditor ≠ a.history.notice.passive.target.debtor := by
    change a.history.notice.active.target.creditor = a.history.defence.counter.creditor at owner
    change a.history.notice.passive.target = _ at passive
    rw [owner,old,passive]
    exact defence.2.2.2.1
  obtain ⟨forward,reverse⟩ := barred_with_other a.history.book a.history.notice second a.knownThrough
    (parties_barred _ _ diff) distinct
  exact ⟨o,w,transferred,reached,SetoffPostingConsistency.posting_witness _ (forward.trans run),
    SetoffPostingConsistency.posting_witness _ (reverse.trans run)⟩

end Obligations.Audit.AssumedSetoffPartialReview
