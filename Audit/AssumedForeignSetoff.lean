import Audit.Paragraphs
import Audit.AssumedCreditJournal

namespace Obligations.Audit.AssumedForeignSetoff
open Consistency DebtAssumption Setoff Discharge

structure File (P I : Type) where
  defence : AssumedDefenceConsistency.History String P I
  book : Book String P
  notice : Notice P

private def defenceView : Projection (File P I) Unit (AssumedDefenceConsistency.History String P I) Unit :=
  ⟨File.defence,id⟩

private def postingView : Projection (File P I) Unit (Book String P × List (Notice P)) Unit :=
  ⟨fun h => (h.book,[h.notice]),id⟩

variable [DecidableEq P] [DecidableEq I]

theorem parties_barred (n : Notice P) (seen : Surety.Moment)
    (diff : n.active.target.creditor ≠ n.passive.target.debtor) : n.permitted seen = some false := by
  change Delay.together (some (n.declarant == n.active.target.creditor && _ &&
    n.declarant == n.passive.target.debtor && _ && _) :: _) = _
  by_cases active : n.declarant = n.active.target.creditor
  · have passive : n.declarant ≠ n.passive.target.debtor := active ▸ diff
    have no : (n.declarant == n.passive.target.debtor) = false := by simpa using passive
    simp [no,Delay.together]
  · have no : (n.declarant == n.active.target.creditor) = false := by simpa using active
    simp [no,Delay.together]

/-- Для отдельного заявления личности участников достаточны для проверки
проводок даже при отсутствии решения о переводе долга. -/
theorem foreign_posting (b : Book String P) (n : Notice P) (cut known : Surety.Moment)
    (diff : n.active.target.creditor ≠ n.passive.target.debtor) :
    ∃ r, evaluate b [n] known = .ok r ∧ r.entries = [] ∧
      Composition.Witness (SetoffPostingConsistency.model P) ⟨(b,[n]),cut,known,()⟩ r := by
  have barred := barredNotice b n known (parties_barred n known diff)
  cases run : evaluate b [n] known with
  | error err => simp [run,Except.map] at barred
  | ok r => exact ⟨r,rfl,by simpa [run,Except.map] using barred,
      SetoffPostingConsistency.posting_witness _ run⟩

private def agrees (a : Assessment (File P I) Unit)
    (x : (Objection String P → Bool) × Nat × Nat) (r : Result P) :=
  let h := a.history
  let prior := (AssumedCreditJournal.entries h.defence.state).foldr (fun e v => e.amount+v) 0
  evaluate h.book [h.notice] a.knownThrough = .ok r ∧ r.entries = [] ∧
    prior + x.2.1 + r.applied h.notice.id = h.defence.file.debt.claim.quantity ∧
    x.2.2 + r.applied h.notice.id = h.defence.counter.quantity

def model (P I : Type) [DecidableEq P] [DecidableEq I] :=
  Composition.model (AssumedDefenceConsistency.model String P I) (SetoffPostingConsistency.model P)
    defenceView postingView agrees

/-- Заявление касается долга нового должника и встречного требования,
принадлежащего прежнему. Идентификаторы и стороны сверяются по делу. -/
def domain (a : Assessment (File P I) Unit) :=
  let h := a.history.defence
  let n := a.history.notice
  (AssumedDefenceConsistency.model String P I).admissible (defenceView a) ∧
    n.active.target.duty = h.counter.id ∧ n.active.target.creditor = h.counter.creditor ∧
    n.active.target.debtor = h.counter.debtor ∧ n.passive.target =
      ⟨h.file.agreement.ref.contract,h.file.agreement.ref.debt,h.file.agreement.ref.incoming,h.file.agreement.ref.creditor⟩

def registeredCase (P I : Type) [DecidableEq P] [DecidableEq I] :=
  {model P I with admissible := domain}

theorem joint : JointlyRealizable (registeredCase P I) := by
  intro a domainOk
  obtain ⟨valid,_,owner,_,passive⟩ := domainOk
  let h := a.history.defence
  let n := a.history.notice
  have old := valid.2.2.2.2
  change a.history.defence.counter.creditor = a.history.defence.file.agreement.ref.original at old
  have diff := valid.2.2.2.1
  have distinct : n.active.target.creditor ≠ n.passive.target.debtor := by
    change a.history.notice.active.target.creditor ≠ a.history.notice.passive.target.debtor
    rw [owner,old,passive]
    exact diff
  have barred := barredNotice a.history.book n a.knownThrough (parties_barred n _ distinct)
  cases run : evaluate a.history.book [n] a.knownThrough with
  | error err => simp [run,Except.map] at barred
  | ok r =>
    have empty : r.entries = [] := by simpa [run,Except.map] using barred
    have zero : r.applied n.id = 0 := by simp [Result.applied,empty]
    obtain ⟨x,wx⟩ := AssumedDefenceConsistency.defence_realizable (defenceView a) valid
    have wy := SetoffPostingConsistency.posting_witness (postingView a) run
    refine ⟨(x,r),(Composition.witness_iff ..).mpr ⟨wx,wy,run,empty,?_⟩⟩
    have bal := AssumedCreditJournal.exported_balance h.file a.cut a.knownThrough h.state h.decision valid.1
    change _ + x.2.1 + r.applied n.id = _ ∧ x.2.2 + r.applied n.id = _
    rw [zero,wx.1.2]
    exact ⟨by simpa using bal,by exact Nat.add_zero _⟩

theorem registered_defence : Paragraphs.Specializes (AssumedDefenceConsistency.model String P I)
    (Paragraphs.entry ⟨.succession,12⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

theorem registered_posting [DecidableEq Q] : Paragraphs.Specializes (SetoffPostingConsistency.model Q)
    (Paragraphs.entry ⟨.termination,3⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg


structure AgreementFile (P I : Type) extends File P I where
  signed : Surety.Moment
  consent : Option Surety.Moment
  advance : Option (String × Surety.Moment) := none

private def transferView : Projection (AgreementFile P I) Unit (DebtAssumptionConsistency.History String P) Unit :=
  ⟨fun h => ⟨h.defence.file.agreement,h.defence.file.facts,h.signed,h.consent,h.advance⟩,id⟩

private def caseView : Projection (AgreementFile P I) Unit (File P I) Unit := ⟨AgreementFile.toFile,id⟩

private theorem run_decision (source : Source String P I) (r : Ref String P)
    (journal : List (ClaimTransfer.Entry String (Posting String P I)))
    (capacity : String → Option (Capacity String P)) (decideAt : Surety.Moment → Except Problem Decision)
    (cut : Surety.Moment) (s : Running String P source.claim.quantity) (d : Decision)
    (ok : source.run r journal capacity decideAt cut = .ok (s,d)) : decideAt cut = .ok d := by
  unfold Source.run at ok
  simp only [bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at ok
  repeat' first | contradiction | split at ok
  cases ok
  assumption

theorem decision_at_cut (f : DebtAssumption.File String P I) (cut known : Surety.Moment)
    (s : Running String P f.debt.claim.quantity) (d : Decision) (ran : f.atTime cut known = .ok (s,d)) :
    f.agreement.decide f.facts cut known = .ok d := by
  unfold DebtAssumption.File.atTime at ran
  simp only [bind,Except.bind] at ran
  split at ran <;> first | contradiction | exact run_decision f.debt _ _ _ (fun time => f.agreement.decide f.facts time known) cut s d ran

def agreementCase (P I : Type) [DecidableEq P] [DecidableEq I] :=
  Composition.model (DebtAssumptionConsistency.model String P) (registeredCase P I) transferView caseView
    (fun a d _ => d = a.history.defence.decision ∧ d.mode = .replacement ∧
      d.effective = some a.history.defence.start)

theorem agreement_joint : JointlyRealizable (agreementCase P I) := by
  intro a valid
  obtain ⟨d,wd⟩ := DebtAssumptionConsistency.transfer_realizable (transferView a) valid.1
  obtain ⟨out,wo⟩ := joint (caseView a) valid.2
  have legal := valid.2.1
  let h := a.history.defence
  have run := decision_at_cut h.file a.cut a.knownThrough h.state h.decision legal.1
  have observation := wd.2 () () (.decision _) rfl
  change h.file.agreement.decide h.file.facts a.cut a.knownThrough = .ok d at observation
  have eq := Except.ok.inj (observation.symm.trans run)
  exact ⟨(d,out),(Composition.witness_iff ..).mpr
    ⟨wd,wo,eq,eq.symm ▸ legal.2.1,eq.symm ▸ legal.2.2.1⟩⟩

theorem replacement_at_cut (a : Assessment (AgreementFile P I) Unit)
    (w : Composition.Witness (agreementCase P I) a o) :
    o.1.finding = .transferred ∧ a.cut.before a.history.defence.start = false ∧
      a.history.defence.file.agreement.signers ≠ .creditorAndIncoming := by
  have coherent := w.1.1.2
  obtain ⟨_,mode,date⟩ := w.1.2.2
  have incoming : o.1.mode.owesIncoming = true := by rw [mode]; rfl
  have done := coherent.1.mp incoming
  obtain ⟨t,effective,reached⟩ := coherent.2.2.mp done
  have same := Option.some.inj (date.symm.trans effective)
  refine ⟨done,same ▸ reached,?_⟩
  intro signers
  have old := coherent.2.1.mpr (Or.inr signers)
  rw [mode] at old
  contradiction

/-- По обычному условию у трёхстороннего соглашения отправная дата —
подписание, у соглашения должников — согласие или уведомление о переводе
при предварительном согласии. Затем учитывается согласованная отсрочка. -/
def replacementDate (signers : Signers) (signed : Surety.Moment) (consent delay : Option Surety.Moment) :=
  let base := match signers with
    | .three => some signed
    | .debtors => consent
    | .creditorAndIncoming => none
  base.map fun t => delay.elim t (ClaimTransfer.Future.later t)

private theorem ordinary_dates (signers : Signers) (business : Business) (signed cut : Surety.Moment)
    (consent delay : Option Surety.Moment) (start : Surety.Moment) :
    let d := ordinaryOutcome signers business signed cut consent delay
    (d.mode = .replacement ∧ d.effective = some start) ↔
      cut.before signed = false ∧ replacementDate signers signed consent delay = some start ∧
        cut.before start = false := by
  cases signers <;> cases consent <;> cases delay <;>
    simp [ordinaryOutcome,replacementDate,Id.run] <;>
    repeat' first | split | constructor | rfl | contradiction | simp_all
  all_goals intro eq; subst start
  all_goals first | assumption | (simp [ClaimTransfer.Future.later,Surety.Moment.before] at *; split <;> (try simp_all) <;> omega)

/-- Общая область трёх параграфов выражена через даты исходного соглашения.
Решение и дата вступления в силу не задаются как предпосылка. -/
theorem calendar_exact (a : Assessment (AgreementFile P I) Unit)
    (transfer : (DebtAssumptionConsistency.model String P).admissible (transferView a))
    (facts : let h := a.history.defence
      h.file.atTime a.cut a.knownThrough = .ok (h.state,h.decision) ∧
      h.counter.creditor = h.file.agreement.ref.original)
    (targets : let h := a.history.defence
      let n := a.history.notice
      n.active.target.duty = h.counter.id ∧ n.active.target.creditor = h.counter.creditor ∧
        n.active.target.debtor = h.counter.debtor ∧ n.passive.target =
        ⟨h.file.agreement.ref.contract,h.file.agreement.ref.debt,h.file.agreement.ref.incoming,h.file.agreement.ref.creditor⟩) :
    (agreementCase P I).admissible a ↔
      a.cut.before a.history.signed = false ∧
      replacementDate a.history.defence.file.agreement.signers a.history.signed a.history.consent
        a.history.defence.file.agreement.notBefore = some a.history.defence.start ∧
      a.cut.before a.history.defence.start = false := by
  let h := a.history.defence
  let d := ordinaryOutcome h.file.agreement.signers h.file.agreement.business
    a.history.signed a.cut a.history.consent h.file.agreement.notBefore
  obtain ⟨out,w⟩ := DebtAssumptionConsistency.transfer_realizable (transferView a) transfer
  have obs := w.2 () () (.decision _) rfl
  have run := decision_at_cut h.file a.cut a.knownThrough h.state h.decision facts.1
  change h.file.agreement.decide h.file.facts a.cut a.knownThrough = .ok out at obs
  have same := Except.ok.inj (run.symm.trans obs)
  have schedule := w.1.1
  change out = (if a.history.advance.isSome && d.finding == .noConsent then
    {d with finding := .awaitingNotice} else d) at schedule
  have fields : h.decision.mode = d.mode ∧ h.decision.effective = d.effective := by
    rw [same,schedule]
    split <;> exact ⟨rfl,rfl⟩
  apply Iff.trans _ (ordinary_dates h.file.agreement.signers h.file.agreement.business a.history.signed
    a.cut a.history.consent h.file.agreement.notBefore h.start)
  change _ ↔ d.mode = .replacement ∧ d.effective = some h.start
  rw [← fields.1,← fields.2]
  exact ⟨fun valid => ⟨valid.2.1.2.1,valid.2.1.2.2.1⟩,
    fun ⟨mode,date⟩ => ⟨transfer,⟨facts.1,mode,date,transfer.2.2.2.1,facts.2⟩,targets⟩⟩

/-- Факты одного дела остаются общими при переходе между срезами.
Состояние и решение заполняются результатом публичного расчёта на дату. -/
def onDate (h : AgreementFile P I) (cut known : Surety.Moment)
    (s : Running String P h.defence.file.debt.claim.quantity) (d : Decision) :
    Assessment (AgreementFile P I) Unit :=
  ⟨{h with defence := {h.defence with state := s,decision := d}},cut,known,()⟩

theorem across_dates (h : AgreementFile P I) (known : Surety.Moment) (dates : List Surety.Moment)
    (runs : ∀ t ∈ dates, ∃ s d, h.defence.file.atTime t known = .ok (s,d))
    (valid : ∀ t ∈ dates, (DebtAssumptionConsistency.model String P).admissible
      (transferView (⟨h,t,known,()⟩ : Assessment _ Unit)))
    (owner : h.defence.counter.creditor = h.defence.file.agreement.ref.original)
    (targets : h.notice.active.target.duty = h.defence.counter.id ∧
      h.notice.active.target.creditor = h.defence.counter.creditor ∧
      h.notice.active.target.debtor = h.defence.counter.debtor ∧ h.notice.passive.target =
        ⟨h.defence.file.agreement.ref.contract,h.defence.file.agreement.ref.debt,
         h.defence.file.agreement.ref.incoming,h.defence.file.agreement.ref.creditor⟩)
    (different : h.defence.file.agreement.ref.original ≠ h.defence.file.agreement.ref.incoming) :
    ∃ r, evaluate h.book [h.notice] known = .ok r ∧ r.entries = [] ∧
      ∀ t ∈ dates, ∃ s d, h.defence.file.atTime t known = .ok (s,d) ∧
        let a := onDate h t known s d
        Composition.Witness (DebtAssumptionConsistency.model String P) (transferView a) d ∧
        Composition.Witness (SetoffPostingConsistency.model P) (postingView (caseView a)) r ∧
        ((t.before h.signed = false ∧ replacementDate h.defence.file.agreement.signers h.signed
            h.consent h.defence.file.agreement.notBefore = some h.defence.start ∧ t.before h.defence.start = false) ↔
          ∃ x, Composition.Witness (agreementCase P I) a (d,x,r)) := by
  have mismatch : h.notice.active.target.creditor ≠ h.notice.passive.target.debtor := by
    rw [targets.2.1,owner,targets.2.2.2]
    exact different
  have barred := barredNotice h.book h.notice known (parties_barred _ _ mismatch)
  cases book : evaluate h.book [h.notice] known with
  | error e => simp [book,Except.map] at barred
  | ok r =>
    refine ⟨r,rfl,by simpa [book,Except.map] using barred,?_⟩
    intro t ht
    obtain ⟨s,d,run⟩ := runs t ht
    let a := onDate h t known s d
    have allowed : (DebtAssumptionConsistency.model String P).admissible (transferView a) := valid t ht
    obtain ⟨z,wz⟩ := DebtAssumptionConsistency.transfer_realizable _ allowed
    have decision := decision_at_cut _ _ _ _ _ run
    have obs := wz.2 () () (.decision _) rfl
    change h.defence.file.agreement.decide h.defence.file.facts t known = .ok z at obs
    have eq := Except.ok.inj (obs.symm.trans decision)
    subst z
    refine ⟨s,d,run,wz,SetoffPostingConsistency.posting_witness _ book,?_⟩
    have cal := calendar_exact a allowed ⟨run,owner⟩ targets
    constructor
    · intro reached
      have eligible := cal.mpr reached
      obtain ⟨⟨result,x,ledger⟩,w⟩ := agreement_joint a eligible
      have sameD : result = d := w.1.2.2.1
      have sameR := w.1.2.1.2.2.1
      change evaluate h.book [h.notice] known = .ok ledger at sameR
      cases sameD
      cases Except.ok.inj (sameR.symm.trans book)
      exact ⟨x,w⟩
    · rintro ⟨x,w⟩
      obtain ⟨_,mode,date⟩ := w.1.2.2
      exact cal.mp ⟨allowed,⟨run,mode,date,different,owner⟩,targets⟩

theorem registered_transfer : Paragraphs.Specializes (DebtAssumptionConsistency.model String P)
    (Paragraphs.entry ⟨.succession,11⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg | apply Paragraphs.Specializes.arg

end Obligations.Audit.AssumedForeignSetoff
