import Audit.AssumedSetoffPartialReview

namespace Obligations.Audit.AssumedSetoffCalendar
open Consistency DebtAssumption Setoff AssumedForeignSetoff

/-- Для фиксированной даты осведомлённости проверка второй книги одна
на все даты оценки. На каждой дате общий исход существует ровно когда
состоялась замена и удалось провести пересчёт. -/
theorem dates_exact [DecidableEq P] [DecidableEq I] (h : AgreementFile P I)
    (second : Notice P) (distinct : h.notice.id ≠ second.id)
    (known : Surety.Moment) (dates : List Surety.Moment)
    (runs : ∀ t ∈ dates, ∃ s d, h.defence.file.atTime t known = .ok (s,d))
    (valid : ∀ t ∈ dates, (DebtAssumptionConsistency.model String P).admissible
      ⟨⟨h.defence.file.agreement,h.defence.file.facts,h.signed,h.consent,h.advance⟩,t,known,()⟩)
    (owner : h.defence.counter.creditor = h.defence.file.agreement.ref.original)
    (targets : h.notice.active.target.duty = h.defence.counter.id ∧
      h.notice.active.target.creditor = h.defence.counter.creditor ∧
      h.notice.active.target.debtor = h.defence.counter.debtor ∧ h.notice.passive.target =
        ⟨h.defence.file.agreement.ref.contract,h.defence.file.agreement.ref.debt,
         h.defence.file.agreement.ref.incoming,h.defence.file.agreement.ref.creditor⟩)
    (different : h.defence.file.agreement.ref.original ≠ h.defence.file.agreement.ref.incoming) :
    ∃ first, evaluate h.book [h.notice] known = .ok first ∧ first.entries = [] ∧
      ∀ t ∈ dates, ∃ s d, h.defence.file.atTime t known = .ok (s,d) ∧ ∀ r : Result P,
        (t.before h.signed = false ∧
         replacementDate h.defence.file.agreement.signers h.signed h.consent
           h.defence.file.agreement.notBefore = some h.defence.start ∧ t.before h.defence.start = false ∧
         evaluate (sourceBook h.book [h.notice.id]) [second] known = .ok r) ↔
        (∃ x, Composition.Witness (agreementCase P I) (onDate h t known s d) (d,x,first) ∧
          ∀ ns ∈ [[h.notice,second],[second,h.notice]],
            evaluate h.book ns known = .ok r ∧ Composition.Witness (SetoffPostingConsistency.model P)
              ⟨(h.book,ns),t,known,()⟩ r) := by
  obtain ⟨first,single,empty,all⟩ := across_dates h known dates runs valid owner targets different
  have mismatch : h.notice.active.target.creditor ≠ h.notice.passive.target.debtor := by
    rw [targets.2.1,owner,targets.2.2.2]
    exact different
  obtain ⟨forward,reverse⟩ := barred_with_other h.book h.notice second known
    (parties_barred _ _ mismatch) distinct
  refine ⟨first,single,empty,?_⟩
  intro t ht
  obtain ⟨s,d,ran,_,_,calendar⟩ := all t ht
  refine ⟨s,d,ran,?_⟩
  intro r
  constructor
  · rintro ⟨signed,start,reached,clean⟩
    obtain ⟨x,wx⟩ := calendar.mp ⟨signed,start,reached⟩
    refine ⟨x,wx,?_⟩
    intro ns member
    have order : ns = [h.notice,second] ∨ ns = [second,h.notice] := by simpa using member
    have posted : evaluate h.book ns known = .ok r := by
      rcases order with rfl | rfl
      · exact forward.trans clean
      · exact reverse.trans clean
    exact ⟨posted,SetoffPostingConsistency.posting_witness _ posted⟩
  · rintro ⟨x,wx,w⟩
    obtain ⟨signed,start,reached⟩ := calendar.mpr ⟨x,wx⟩
    exact ⟨signed,start,reached,forward.symm.trans (w _ (.head _)).1⟩

/-- Начало замены и состояние счёта восстанавливаются из документов.
Ранее сохранённое значение начала замены в файле можно пересматривать.
Ошибка чтения журнала исключает общий исход на соответствующем срезе. -/
theorem from_documents [DecidableEq P] [DecidableEq I] (h : AgreementFile P I)
    (second : Notice P) (distinct : h.notice.id ≠ second.id) (cut known : Surety.Moment)
    (valid : (DebtAssumptionConsistency.model String P).admissible
      ⟨⟨h.defence.file.agreement,h.defence.file.facts,h.signed,h.consent,h.advance⟩,cut,known,()⟩)
    (owner : h.defence.counter.creditor = h.defence.file.agreement.ref.original)
    (targets : h.notice.active.target.duty = h.defence.counter.id ∧
      h.notice.active.target.creditor = h.defence.counter.creditor ∧
      h.notice.active.target.debtor = h.defence.counter.debtor ∧ h.notice.passive.target =
        ⟨h.defence.file.agreement.ref.contract,h.defence.file.agreement.ref.debt,
         h.defence.file.agreement.ref.incoming,h.defence.file.agreement.ref.creditor⟩)
    (r : Result P) :
    ((∃ sd, h.defence.file.atTime cut known = .ok sd) ∧ cut.before h.signed = false ∧
      (∃ start, replacementDate h.defence.file.agreement.signers h.signed h.consent
        h.defence.file.agreement.notBefore = some start ∧ cut.before start = false) ∧
      evaluate (sourceBook h.book [h.notice.id]) [second] known = .ok r) ↔
    ∃ start s d x first,
      let dated := onDate {h with defence := {h.defence with start}} cut known s d
      h.defence.file.atTime cut known = .ok (s,d) ∧
      Composition.Witness (agreementCase P I) dated (d,x,first) ∧
      ∀ ns ∈ [[h.notice,second],[second,h.notice]], evaluate h.book ns known = .ok r ∧
        Composition.Witness (SetoffPostingConsistency.model P) ⟨(h.book,ns),cut,known,()⟩ r := by
  have check (start : Surety.Moment) (s d) (ran : h.defence.file.atTime cut known = .ok (s,d)) :=
    dates_exact {h with defence := {h.defence with start}} second distinct known [cut]
      (by
        intro t ht
        obtain rfl : t = cut := by simpa using ht
        exact ⟨s,d,ran⟩)
      (by
        intro t ht
        obtain rfl : t = cut := by simpa using ht
        exact valid)
      owner targets valid.2.2.2.1
  constructor
  · rintro ⟨⟨⟨s,d⟩,ran⟩,signed,⟨start,date,reached⟩,posted⟩
    obtain ⟨first,_,_,all⟩ := check start s d ran
    obtain ⟨s',d',ran',iff⟩ := all cut (.head _)
    obtain ⟨x,wx,orders⟩ := (iff r).mp ⟨signed,date,reached,posted⟩
    exact ⟨start,s',d',x,first,ran',wx,orders⟩
  · rintro ⟨start,s,d,x,first,ran,wx,orders⟩
    obtain ⟨ledger,single,_,all⟩ := check start s d ran
    obtain ⟨s',d',ran',iff⟩ := all cut (.head _)
    cases Except.ok.inj (ran.symm.trans ran')
    have firstRun := wx.1.2.1.2.2.1
    change evaluate h.book [h.notice] known = .ok first at firstRun
    cases Except.ok.inj (firstRun.symm.trans single)
    obtain ⟨signed,date,reached,posted⟩ := (iff r).mpr ⟨x,wx,orders⟩
    exact ⟨⟨_,ran⟩,signed,⟨start,date,reached⟩,posted⟩

end Obligations.Audit.AssumedSetoffCalendar
