import Audit.AssumedForeignSetoff

namespace Obligations.Audit.AssumedSetoffEvidence
open Consistency DebtAssumption AssumedForeignSetoff

/-- Пересчитываем дело по исходному журналу на дату оценки и дату
осведомлённости. Ошибка доставки сохраняется как результат проверки. -/
def assess [DecidableEq P] [DecidableEq I] (h : AssumedForeignSetoff.File P I)
    (cut known : Surety.Moment) : Except Problem (Option (AssumedForeignSetoff.File P I)) := do
  let (s,d) ← h.defence.file.atTime cut known
  if d.mode != .replacement then return none
  let some start := d.effective | return none
  return some {h with defence := {h.defence with state := s,decision := d,start}}

variable [DecidableEq P] [DecidableEq I]

theorem missing (h : AssumedForeignSetoff.File P I) (cut known : Surety.Moment) (e : Problem) :
    assess h cut known = .error e ↔ h.defence.file.atTime cut known = .error e := by
  unfold assess
  cases run : h.defence.file.atTime cut known with
  | error err => simp [bind,Except.bind]
  | ok pair =>
    rcases pair with ⟨s,d⟩
    cases m : d.mode <;> cases t : d.effective <;> simp [m,t,bind,Except.bind,pure,Except.pure]

theorem outside_replacement (h : AssumedForeignSetoff.File P I) (cut known : Surety.Moment) :
    assess h cut known = .ok none ↔
      ∃ s d, h.defence.file.atTime cut known = .ok (s,d) ∧ (d.mode ≠ .replacement ∨ d.effective = none) := by
  cases run : h.defence.file.atTime cut known with
  | error e => simp [assess,run,bind,Except.bind]
  | ok pair =>
    rcases pair with ⟨s,d⟩
    have exactPair : (∃ (s' : Running String P h.defence.file.debt.claim.quantity) (d' : Decision),
        (Except.ok (s,d) : Except Problem _) = .ok (s',d') ∧
        (d'.mode ≠ .replacement ∨ d'.effective = none)) ↔ (d.mode ≠ .replacement ∨ d.effective = none) :=
      ⟨fun ⟨_,_,eq,status⟩ => by cases eq; exact status,fun status => ⟨_,_,rfl,status⟩⟩
    rw [exactPair]
    cases m : d.mode <;> cases t : d.effective <;>
      simp [assess,run,m,t,bind,Except.bind,pure,Except.pure]


theorem realized (h : AssumedForeignSetoff.File P I) (cut known : Surety.Moment)
    (owner : h.defence.counter.creditor = h.defence.file.agreement.ref.original)
    (different : h.defence.file.agreement.ref.original ≠ h.defence.file.agreement.ref.incoming)
    (targets : h.notice.active.target.duty = h.defence.counter.id ∧
      h.notice.active.target.creditor = h.defence.counter.creditor ∧
      h.notice.active.target.debtor = h.defence.counter.debtor ∧ h.notice.passive.target =
        ⟨h.defence.file.agreement.ref.contract,h.defence.file.agreement.ref.debt,
         h.defence.file.agreement.ref.incoming,h.defence.file.agreement.ref.creditor⟩)
    (s : Running String P h.defence.file.debt.claim.quantity) (d : Decision)
    (run : h.defence.file.atTime cut known = .ok (s,d)) (start : Surety.Moment) :
    (d.mode = .replacement ∧ d.effective = some start) ↔
      ∃ dated, assess h cut known = .ok (some dated) ∧ dated.defence.start = start ∧
        ∃ o, Composition.Witness (registeredCase P I) ⟨dated,cut,known,()⟩ o ∧
          o.1.2 = (s.account.remaining,h.defence.counter.quantity) ∧ o.2.entries = [] := by
  let updated (t : Surety.Moment) := {h with defence := {h.defence with state := s,decision := d,start := t}}
  constructor
  · rintro ⟨mode,date⟩
    have ok : domain (⟨updated start,cut,known,()⟩ : Assessment _ Unit) :=
      ⟨⟨run,mode,date,different,owner⟩,targets⟩
    obtain ⟨o,w⟩ := joint _ ok
    exact ⟨updated start,by simp [assess,run,mode,date,updated,bind,Except.bind,pure,Except.pure],rfl,o,w,
      w.1.1.2,w.1.2.2.2.1⟩
  · rintro ⟨dated,ok,eq,_⟩
    cases mode : d.mode <;> cases date : d.effective <;>
      simp [assess,run,mode,date,bind,Except.bind,pure,Except.pure] at ok <;> subst dated
    exact ⟨rfl,congrArg some eq⟩

/-- Пока исходный журнал возвращает ошибку, никакой выбор баланса,
решения и даты замены не даёт допустимого дела по этим двум параграфам. -/
theorem error_excludes_extension (h : AssumedForeignSetoff.File P I) (cut known : Surety.Moment)
    (err : assess h cut known = .error e) (s : Running String P h.defence.file.debt.claim.quantity)
    (d : Decision) (start : Surety.Moment) :
    ¬ (registeredCase P I).admissible
      ⟨{h with defence := {h.defence with state := s,decision := d,start := start}},cut,known,()⟩ := by
  intro allowed
  have ok : h.defence.file.atTime cut known = .ok (s,d) := allowed.1.1
  exact Except.noConfusion (ok.symm.trans ((missing h cut known e).mp err))

end Obligations.Audit.AssumedSetoffEvidence
