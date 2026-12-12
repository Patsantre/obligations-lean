import Audit.PaymentSuretyHistory

namespace Obligations.Audit.PaymentSuretyReplay
open PaymentAllocation Consistency PaymentDischargeConsistency PaymentDirectionConsistency
open Surety Security PaymentSuretyHistory

structure Payment where
  day : Nat
  cash : Nat
  facts : Facts

structure Entry extends Posting where
  unapplied : Nat

inductive Issue where
  | chronology | debtMismatch | notFullyDue | allocation (cause : Unresolved)
  deriving DecidableEq

private def snapshot [DecidableEq K] (f : RecoveryFile K P) (other : Installments K P) (day : Nat) :=
  (loanPosition (postedInstallments f.loan f.journal) f.status f.calendar day,
   (postedInstallments other f.journal).position day)

private def assessment (p : Payment) (due : Amounts) : Assessment PaymentConsistency.History Unit :=
  ⟨⟨due,p.cash,.proportional⟩,⟨p.day,0⟩,⟨p.day,0⟩,()⟩

/-- Платежи одного должника одному кредитору даны в порядке зачисления.
В пределах дня сохраняется порядок списка. -/
def replay [DecidableEq K] [DecidableEq P] (f : RecoveryFile K P) (other : Installments K P)
    (previous : Nat) : List Payment → Except Issue (List Entry)
  | [] => .ok []
  | p :: ps =>
    let pair := snapshot f other p.day
    if p.day < previous then .error .chronology
    else if other.id = f.loan.id ∨ other.debtor ≠ f.loan.debtor ∨ other.creditor ≠ f.loan.creditor then
      .error .debtMismatch
    else if pair.1.balance ≠ pair.1.due ∨ pair.2.balance ≠ pair.2.due then .error .notFullyDue
    else do
      let (s,out) ← (report (assessment p ⟨pair.1.due,pair.2.due⟩) p.facts).mapError Issue.allocation
      let entry : Entry := ⟨⟨p.day,s⟩,out .unapplied⟩
      let rest ← replay (withPostings f other [entry.toPosting]) other p.day ps
      return entry :: rest

/-- Независимое условие на проводку: один свидетель распределения и
прекращения требований по остаткам, полученным из текущего журнала. -/
def ValidEntry [DecidableEq K] (f : RecoveryFile K P) (other : Installments K P)
    (previous : Nat) (p : Payment) (e : Entry) : Prop :=
  let (a,b) := snapshot f other p.day
  let base := assessment p ⟨a.due,b.due⟩
  previous ≤ p.day ∧ other.id ≠ f.loan.id ∧ other.debtor = f.loan.debtor ∧
    other.creditor = f.loan.creditor ∧ a.balance = a.due ∧ b.balance = b.due ∧ e.day = p.day ∧
    ∃ k out, p.facts.order p.day = .ok k ∧
      Composition.Witness combined {base with history := {base.history with order := k}} (e.shares,out) ∧
      out .unapplied = e.unapplied

inductive Trace [DecidableEq K] (other : Installments K P) :
    RecoveryFile K P → Nat → List Payment → List Entry → Prop
  | nil : Trace other f prev [] []
  | cons : ValidEntry f other prev p e →
      Trace other (withPostings f other [e.toPosting]) p.day ps es →
      Trace other f prev (p :: ps) (e :: es)

theorem replay_iff_trace [DecidableEq K] [DecidableEq P] (f : RecoveryFile K P)
    (other : Installments K P) (previous : Nat) (ps : List Payment) (es : List Entry) :
    replay f other previous ps = .ok es ↔ Trace other f previous ps es := by
  induction ps generalizing f previous es with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons p ps ih =>
    let pair := snapshot f other p.day
    let base := assessment p ⟨pair.1.due,pair.2.due⟩
    have clock : base.knownThrough.before base.cut = false := by simp [base,assessment,Moment.before]
    constructor
    · intro run
      unfold replay at run
      split at run <;> try contradiction
      split at run <;> try contradiction
      dsimp only at run
      split at run <;> try contradiction
      rename_i ordered ids due
      simp only [not_or,Classical.not_not] at ids due
      cases h : report base p.facts with
      | error err => change ((report base p.facts).mapError Issue.allocation).bind _ = _ at run
                     simp [h,Except.bind,Except.mapError] at run
      | ok row =>
        obtain ⟨s,out⟩ := row
        let e : Entry := ⟨⟨p.day,s⟩,out .unapplied⟩
        change ((report base p.facts).mapError Issue.allocation).bind _ = _ at run
        rw [h] at run
        change (replay (withPostings f other [e.toPosting]) other p.day ps).bind _ = _ at run
        cases tail : replay (withPostings f other [e.toPosting]) other p.day ps with
        | error err => simp [tail,Except.bind] at run
        | ok rest =>
          have eq : e :: rest = es := by simpa [tail,Except.bind,pure,Except.pure,e] using run
          cases eq
          apply Trace.cons _ ((ih ..).mp tail)
          obtain ⟨k,selected,w⟩ := (report_iff_witness base p.facts clock s out).mp h
          exact ⟨by omega,ids.1,ids.2.1,ids.2.2,due.1,due.2,rfl,k,out,selected,w,rfl⟩
    · intro trace
      cases trace with
      | cons valid tail =>
        obtain ⟨ord,id,debtor,creditor,first,second,day,k,out,selected,w,unused⟩ := valid
        have h := (report_iff_witness base p.facts clock _ out).mpr ⟨k,selected,w⟩
        rename_i e rest
        have same : (⟨⟨p.day,e.shares⟩,out .unapplied⟩ : Entry) = e := by
          cases e with | mk posting u => cases posting; simp_all
        have next := congrArg (fun x : Entry => withPostings f other [x.toPosting]) same
        have dues : ¬ (pair.1.balance ≠ pair.1.due ∨ pair.2.balance ≠ pair.2.due) :=
          fun bad => bad.elim (fun ne => ne first) (fun ne => ne second)
        have ids : ¬ (other.id = f.loan.id ∨ other.debtor ≠ f.loan.debtor ∨ other.creditor ≠ f.loan.creditor) :=
          fun bad => bad.elim id (fun ne => ne.elim (fun n => n debtor) (fun n => n creditor))
        simp only [replay,if_neg (Nat.not_lt.mpr ord),if_neg ids,if_neg dues]
        change ((report base p.facts).mapError Issue.allocation).bind _ = _
        rw [h]
        change (replay _ other p.day ps).bind _ = _
        change withPostings f other [⟨p.day,e.shares⟩] = withPostings f other [e.toPosting] at next
        rw [next,(ih ..).mpr tail]
        exact congrArg Except.ok (congrArg (· :: rest) same)

/-- Успешная обработка платежей даёт одновременно свидетелей по каждому
платежу и обеспеченный остаток на любом выбранном срезе. -/
theorem replay_secured_result [DecidableEq K] [DecidableEq P] (f : RecoveryFile K P)
    (other : Installments K P) (identified : other.id ≠ f.loan.id) (previous : Nat)
    (ps : List Payment) (es : List Entry) (run : replay f other previous ps = .ok es)
    (cut : Nat) (parts : PrincipalParts) (read : f.principalParts cut .securedFirstByAgreement = .ok parts) :
    let posted := es.map Entry.toPosting
    let balance := (snapshot f other cut).1.balance - credited (fun e => e.shares.first) cut posted
    let used := credited (fun e => if f.terms.effectiveFrom ≤ e.day then e.shares.first else 0) cut posted
    let secured := min balance (parts.secured - used)
    Trace other f previous ps es ∧ (withPostings f other posted).principalParts cut .securedFirstByAgreement =
      .ok ⟨secured,balance-secured⟩ :=
  ⟨(replay_iff_trace ..).mp run,agreed_parts_after_postings f other identified _ cut parts read⟩

/-- Суммарная величина по записям, относящимся к выбранному дню или ранее. -/
def sumThrough (day value : X → Nat) (cut : Nat) : List X → Nat
  | [] => 0
  | x :: xs => (if day x ≤ cut then value x else 0) + sumThrough day value cut xs

/-- На каждом дневном срезе каждая поступившая сумма ровно один раз входит
либо в зачтённые доли, либо в незачисленную часть. -/
theorem cash_conserved [DecidableEq K] [DecidableEq P] (f : RecoveryFile K P)
    (other : Installments K P) (previous : Nat) (ps : List Payment) (es : List Entry)
    (run : replay f other previous ps = .ok es) (cut : Nat) :
    sumThrough Payment.day Payment.cash cut ps =
      credited (fun e => e.shares.first) cut (es.map Entry.toPosting) +
      credited (fun e => e.shares.second) cut (es.map Entry.toPosting) +
      sumThrough (fun e : Entry => e.day) Entry.unapplied cut es := by
  have trace := (replay_iff_trace ..).mp run
  clear run
  induction trace with
  | nil => rfl
  | @cons f prev p e ps es valid _ ih =>
    obtain ⟨_,_,_,_,_,_,day,k,out,_,w,unused⟩ := valid
    have cash := w.1.2.2.2
    change out .unapplied + e.shares.total = p.cash at cash
    rw [unused] at cash
    simp only [Amounts.total] at cash
    by_cases visible : p.day ≤ cut <;>
      simp only [List.map_cons,credited,sumThrough,day,visible,if_true,if_false] <;> omega

/-- Промежуточный расчёт по всем поступлениям до конца выбранного дня
воспроизводит в точности начальную часть итоговой ведомости. -/
theorem replay_through_day [DecidableEq K] [DecidableEq P] (f : RecoveryFile K P)
    (other : Installments K P) (previous : Nat) (ps : List Payment) (es : List Entry)
    (run : replay f other previous ps = .ok es) (cut : Nat) :
    replay f other previous (ps.takeWhile (fun p => decide (p.day ≤ cut))) =
      .ok (es.takeWhile (fun e => decide (e.day ≤ cut))) := by
  apply (replay_iff_trace ..).mpr
  have trace := (replay_iff_trace ..).mp run
  clear run
  induction trace with
  | nil => exact .nil
  | @cons f prev p e ps es valid _ ih =>
    have day := valid.2.2.2.2.2.2.1
    by_cases visible : p.day ≤ cut
    · simpa [List.takeWhile,day,visible] using Trace.cons valid ih
    · simp [List.takeWhile,day,visible]
      exact .nil

private theorem before_trace [DecidableEq K] {other : Installments K P}
    {f : RecoveryFile K P} {prev : Nat} {ps : List Payment} {es : List Entry}
    (tr : Trace other f prev ps es) (value : Posting → Nat) (cut : Nat) (future : cut < prev) :
    credited value cut (es.map Entry.toPosting) = 0 := by
  induction tr with
  | nil => rfl
  | @cons f prev p e _ es valid _ ih =>
    have later := valid.1
    have day := valid.2.2.2.2.2.2.1
    have passed : cut < p.day := by omega
    simp [credited,day,Nat.not_le.mpr passed,ih passed]

private theorem prefix_credit [DecidableEq K] {other : Installments K P}
    {f : RecoveryFile K P} {prev : Nat} {ps : List Payment} {es : List Entry}
    (tr : Trace other f prev ps es) (value : Posting → Nat) (cut : Nat) :
    credited value cut ((es.takeWhile (fun e => decide (e.day ≤ cut))).map Entry.toPosting) =
      credited value cut (es.map Entry.toPosting) := by
  induction tr with
  | nil => rfl
  | @cons f prev p e ps es valid tail ih =>
    have day := valid.2.2.2.2.2.2.1
    by_cases visible : p.day ≤ cut
    · simp [List.takeWhile,credited,day,visible,ih]
    · simp [List.takeWhile,credited,day,visible,before_trace tail value cut (Nat.lt_of_not_ge visible)]

/-- Проведённый заново дневной срез воспроизводит и расчёт обеспеченной
части основного долга при договорном приоритете. -/
theorem dated_secured_replay [DecidableEq K] [DecidableEq P]
    (f : RecoveryFile K P) (other : Installments K P) (identified : other.id ≠ f.loan.id)
    (previous : Nat) (ps : List Payment) (es : List Entry) (run : replay f other previous ps = .ok es)
    (cut : Nat) (p : PrincipalParts) (read : f.principalParts cut .securedFirstByAgreement = .ok p) :
    ∃ throughCut, replay f other previous (ps.takeWhile (fun x => decide (x.day ≤ cut))) = .ok throughCut ∧
      (withPostings f other (throughCut.map Entry.toPosting)).principalParts cut .securedFirstByAgreement =
        (withPostings f other (es.map Entry.toPosting)).principalParts cut .securedFirstByAgreement := by
  have tr := (replay_iff_trace ..).mp run
  let throughCut := es.takeWhile (fun e => decide (e.day ≤ cut))
  refine ⟨throughCut,replay_through_day f other previous ps es run cut,?_⟩
  rw [agreed_parts_after_postings f other identified (throughCut.map Entry.toPosting) cut p read,
    agreed_parts_after_postings f other identified (es.map Entry.toPosting) cut p read]
  dsimp only [throughCut]
  rw [prefix_credit tr _ cut,prefix_credit tr _ cut]

/-- Условия на будущие даты проверяются по исходному графику. При меньших
остатках допустимость долей выражена арифметическим условием гл. 2. -/
def ready [DecidableEq K] (f : RecoveryFile K P) (other : Installments K P) (p : Payment) :=
  let pair := snapshot f other p.day
  pair.1.balance = pair.1.due ∧ pair.2.balance = pair.2.due ∧
    ∃ k, p.facts.order p.day = .ok k ∧
      ∀ b : Amounts, b.first ≤ pair.1.due → b.second ≤ pair.2.due →
        PaymentConsistency.History.feasible ⟨b,min p.cash (room k b),k⟩

/-- Для назначения и последовательного погашения доли всегда целые.
При пропорции достаточно нулевой суммы либо полного покрытия обоих долгов. -/
theorem ready_of_order [DecidableEq K] (f : RecoveryFile K P) (other : Installments K P)
    (p : Payment) (k : Order) (selected : p.facts.order p.day = .ok k) :
    let a := snapshot f other p.day
    a.1.balance = a.1.due → a.2.balance = a.2.due →
    (k = .proportional → p.cash = 0 ∨ a.1.due + a.2.due ≤ p.cash) → ready f other p := by
  intro a one two prop
  refine ⟨one,two,k,selected,fun b l r => ?_⟩
  cases k with
  | only side => cases side <;> simp [PaymentConsistency.History.feasible,room,Amounts.total] <;> omega
  | firstThen side => simp [PaymentConsistency.History.feasible,room]; omega
  | proportional =>
    rcases prop rfl with zero | covers
    · simp [PaymentConsistency.History.feasible,room,zero]
      exact ⟨0,by simp⟩
    · have enough : b.total ≤ p.cash := by
        change b.first ≤ a.1.due at l
        change b.second ≤ a.2.due at r
        simp only [Amounts.total]; omega
      simp [PaymentConsistency.History.feasible,room,Nat.min_eq_right enough]
      exact ⟨⟨b.first,rfl⟩,⟨b.second,rfl⟩⟩

private theorem ready_after [DecidableEq K] (f : RecoveryFile K P) (other : Installments K P)
    (id : other.id ≠ f.loan.id) (e : Entry) (p : Payment) (ok : ready f other p) :
    ready (withPostings f other [e.toPosting]) other p := by
  obtain ⟨one,two,k,h,fit⟩ := ok
  have pos := positions_after_postings f other id [e.toPosting] p.day
  let next := withPostings f other [e.toPosting]
  let a := snapshot f other p.day
  let b := snapshot next other p.day
  change b.1.balance = a.1.balance - _ ∧ b.1.due = a.1.due - _ ∧
    b.2.balance = a.2.balance - _ ∧ b.2.due = a.2.due - _ at pos
  change a.1.balance = a.1.due at one
  change a.2.balance = a.2.due at two
  obtain ⟨hb,hd,hb',hd'⟩ := pos
  refine ⟨?_,?_,k,h,?_⟩
  · change b.1.balance = b.1.due
    rw [hb,hd,one]
  · change b.2.balance = b.2.due
    rw [hb',hd',two]
  · intro v l r
    change v.first ≤ b.1.due at l
    change v.second ≤ b.2.due at r
    rw [hd] at l
    rw [hd'] at r
    exact fit v (Nat.le_trans l (Nat.sub_le ..)) (Nat.le_trans r (Nat.sub_le ..))

def chronological (previous : Nat) : List Payment → Prop
  | [] => True
  | p :: ps => previous ≤ p.day ∧ chronological p.day ps

/-- На исходных данных, удовлетворяющих условиям графика, очередности и
представимости сумм, существует единственная совместная последовательность. -/
theorem trace_exists_unique [DecidableEq K] [DecidableEq P] (f : RecoveryFile K P)
    (other : Installments K P) (previous : Nat) (ps : List Payment)
    (id : other.id ≠ f.loan.id) (debtor : other.debtor = f.loan.debtor)
    (creditor : other.creditor = f.loan.creditor) (ordered : chronological previous ps)
    (inputs : ∀ p ∈ ps, ready f other p) :
    ∃ es, replay f other previous ps = .ok es ∧ Trace other f previous ps es ∧
      ∀ alternative, Trace other f previous ps alternative → alternative = es := by
  suffices existsTrace : ∃ es, Trace other f previous ps es by
    obtain ⟨es,tr⟩ := existsTrace
    have run := (replay_iff_trace ..).mpr tr
    exact ⟨es,run,tr,fun _ otherTrace => Except.ok.inj (((replay_iff_trace ..).mpr otherTrace).symm.trans run)⟩
  induction ps generalizing f previous with
  | nil => exact ⟨[],.nil⟩
  | cons p ps ih =>
    let pair := snapshot f other p.day
    let b : Amounts := ⟨pair.1.due,pair.2.due⟩
    obtain ⟨one,two,k,selected,fit⟩ := inputs p (.head _)
    have feasible := fit b (Nat.le_refl _) (Nat.le_refl _)
    let a := assessment p b
    have admitted : settlement.admissible {a with history := {a.history with order := k}} :=
      ⟨by simp [a,assessment,Moment.before],feasible⟩
    obtain ⟨⟨s,out⟩,w⟩ := allocation_and_settlement_joint _ ((combined_admissible _).mpr admitted)
    let e : Entry := ⟨⟨p.day,s⟩,out .unapplied⟩
    have good : ValidEntry f other previous p e :=
      ⟨ordered.1,id,debtor,creditor,one,two,rfl,k,out,selected,w,rfl⟩
    obtain ⟨es,tail⟩ := ih (withPostings f other [e.toPosting]) p.day id debtor creditor ordered.2
      (fun q mem => ready_after f other id e q (inputs q (.tail _ mem)))
    exact ⟨e :: es,.cons good tail⟩

/-- Во всех дневных срезах используются одни и те же проводки, полученные
из входных фактов. Отдельная успешная ведомость на каждую дату не требуется. -/
theorem history_joint_result [DecidableEq K] [DecidableEq P] (f : RecoveryFile K P)
    (other : Installments K P) (previous : Nat) (ps : List Payment)
    (id : other.id ≠ f.loan.id) (debtor : other.debtor = f.loan.debtor)
    (creditor : other.creditor = f.loan.creditor) (ordered : chronological previous ps)
    (inputs : ∀ p ∈ ps, ready f other p) :
    ∃ es, replay f other previous ps = .ok es ∧ Trace other f previous ps es ∧
      ∀ cut, let posted := es.map Entry.toPosting
        let first := credited (fun e => e.shares.first) cut posted
        let second := credited (fun e => e.shares.second) cut posted
        let balance := (snapshot f other cut).1.balance - first
        let used := credited (fun e => if f.terms.effectiveFrom ≤ e.day then e.shares.first else 0) cut posted
        sumThrough Payment.day Payment.cash cut ps = first + second +
          sumThrough (fun e : Entry => e.day) Entry.unapplied cut es ∧
        ∀ parts, f.principalParts cut .securedFirstByAgreement = .ok parts →
          let secured := min balance (parts.secured - used)
          (withPostings f other posted).principalParts cut .securedFirstByAgreement =
            .ok ⟨secured,balance-secured⟩ := by
  obtain ⟨es,run,tr,_⟩ := trace_exists_unique f other previous ps id debtor creditor ordered inputs
  exact ⟨es,run,tr,fun cut => ⟨cash_conserved f other previous ps es run cut,
    fun parts read => (replay_secured_result f other id previous ps es run cut parts read).2⟩⟩

/-- Критерий для фактической последовательности. Для следующего шага
берётся только распределение, удовлетворяющее установленной очередности
текущего платежа. Критерий не использует результат replay. -/
def admissiblePayments [DecidableEq K] (f : RecoveryFile K P) (other : Installments K P)
    (previous : Nat) : List Payment → Prop
  | [] => True
  | p :: ps =>
    let pair := snapshot f other p.day
    let b : Amounts := ⟨pair.1.due,pair.2.due⟩
    previous ≤ p.day ∧ other.id ≠ f.loan.id ∧ other.debtor = f.loan.debtor ∧
      other.creditor = f.loan.creditor ∧ pair.1.balance = pair.1.due ∧ pair.2.balance = pair.2.due ∧
      ∃ k, p.facts.order p.day = .ok k ∧
        let used := min p.cash (room k b)
        PaymentConsistency.History.feasible ⟨b,used,k⟩ ∧
          ∀ s, k.Allows b used s →
            admissiblePayments (withPostings f other [⟨p.day,s⟩]) other p.day ps

theorem admissible_iff_trace [DecidableEq K] [DecidableEq P] (f : RecoveryFile K P)
    (other : Installments K P) (previous : Nat) (ps : List Payment) :
    admissiblePayments f other previous ps ↔ ∃ es, Trace other f previous ps es := by
  induction ps generalizing f previous with
  | nil => exact ⟨fun _ => ⟨[],.nil⟩,fun _ => trivial⟩
  | cons p ps ih =>
    let pair := snapshot f other p.day
    let b : Amounts := ⟨pair.1.due,pair.2.due⟩
    let a := assessment p b
    constructor
    · rintro ⟨ord,id,debtor,creditor,one,two,k,selected,fit,future⟩
      have admitted : settlement.admissible {a with history := {a.history with order := k}} :=
        ⟨by simp [a,assessment,Moment.before],fit⟩
      obtain ⟨⟨s,out⟩,w⟩ := allocation_and_settlement_joint _ ((combined_admissible _).mpr admitted)
      let e : Entry := ⟨⟨p.day,s⟩,out .unapplied⟩
      have valid : ValidEntry f other previous p e :=
        ⟨ord,id,debtor,creditor,one,two,rfl,k,out,selected,w,rfl⟩
      obtain ⟨es,tail⟩ := (ih _ _).mp (future s w.1.1)
      exact ⟨e :: es,.cons valid tail⟩
    · rintro ⟨_,tr⟩
      cases tr with
      | @cons _ _ _ e _ es valid tail =>
        obtain ⟨ord,id,debtor,creditor,one,two,day,k,out,selected,w,unused⟩ := valid
        have allowed := w.1.1
        change k.Allows b (min p.cash (room k b)) e.shares at allowed
        refine ⟨ord,id,debtor,creditor,one,two,k,selected,feasible_of_allows allowed,?_⟩
        intro s hs
        cases k.shares_unique _ _ _ _ hs allowed
        have next := (ih _ _).mpr ⟨es,tail⟩
        have posting : (⟨p.day,e.shares⟩ : Posting) = e.toPosting := by
          cases e with | mk row u => cases row; simp_all
        simpa only [posting] using next

theorem admissible_iff_unique_replay [DecidableEq K] [DecidableEq P] (f : RecoveryFile K P)
    (other : Installments K P) (previous : Nat) (ps : List Payment) :
    admissiblePayments f other previous ps ↔ ∃ es, replay f other previous ps = .ok es ∧
      ∀ alt, Trace other f previous ps alt ↔ alt = es := by
  rw [admissible_iff_trace]
  constructor
  · rintro ⟨es,tr⟩
    have run := (replay_iff_trace ..).mpr tr
    exact ⟨es,run,fun alt => ⟨fun h => Except.ok.inj (((replay_iff_trace ..).mpr h).symm.trans run),
      fun eq => eq ▸ tr⟩⟩
  · rintro ⟨es,run,_⟩
    exact ⟨es,(replay_iff_trace ..).mp run⟩

/-- Точное условие на историю платежей обеспечивает одну ведомость
для денежного баланса и обеспеченной части во всех дневных срезах. -/
theorem admissible_iff_joint_history [DecidableEq K] [DecidableEq P] (f : RecoveryFile K P)
    (other : Installments K P) (identified : other.id ≠ f.loan.id) (previous : Nat) (ps : List Payment) :
    admissiblePayments f other previous ps ↔
      ∃ es, Trace other f previous ps es ∧ ∀ cut,
        let posted := es.map Entry.toPosting
        let first := credited (fun e => e.shares.first) cut posted
        let second := credited (fun e => e.shares.second) cut posted
        let balance := (snapshot f other cut).1.balance - first
        let used := credited (fun e => if f.terms.effectiveFrom ≤ e.day then e.shares.first else 0) cut posted
        sumThrough Payment.day Payment.cash cut ps = first + second +
          sumThrough (fun e : Entry => e.day) Entry.unapplied cut es ∧
        ∀ parts, f.principalParts cut .securedFirstByAgreement = .ok parts →
          let secured := min balance (parts.secured - used)
          (withPostings f other posted).principalParts cut .securedFirstByAgreement =
            .ok ⟨secured,balance-secured⟩ := by
  rw [admissible_iff_trace]
  constructor
  · rintro ⟨es,tr⟩
    have run := (replay_iff_trace ..).mpr tr
    exact ⟨es,tr,fun cut => ⟨cash_conserved f other previous ps es run cut,
      fun parts read => (replay_secured_result f other identified previous ps es run cut parts read).2⟩⟩
  · rintro ⟨es,tr,_⟩
    exact ⟨es,tr⟩

private def loan (key amount : Nat) : Installments Nat String :=
  ⟨key,"компания","банк",1,amount,[⟨5,amount⟩],by simp,[]⟩
private def file : RecoveryFile Nat String where
  loan := loan 1 100
  terms := {
    id := 7, debtor := "компания", creditor := "банк", surety := "поручитель"
    formation := .writtenAgreement, scope := .specified 1, effectiveFrom := 1, totalPaymentLimit := some 50}

private def payment (day cash : Nat) (dir : Direction Side) : Payment :=
  ⟨day,cash,⟨.dated 5 5,.securedOtherwise,.unsecured,fun _ => false,dir⟩⟩

theorem repeated_payment_example :
    let other := loan 2 60
    let ps := [payment 7 45 (.atPayment .second),payment 7 40 .absent,payment 8 100 (.atPayment .first)]
    (replay file other 0 ps).map (fun entries =>
      (entries.map (fun e => (e.shares.first,e.shares.second,e.unapplied)),
        (withPostings file other (entries.map Entry.toPosting)).principalParts 8 .securedFirstByAgreement)) =
      .ok ([(0,45,0),(25,15,0),(75,0,25)],.ok ⟨0,0⟩) ∧
    replay file other 0 [payment 8 40 .absent,payment 7 45 (.atPayment .second)] = .error .chronology := by
  exact ⟨rfl,rfl⟩

theorem cash_and_security_by_day :
    let other := loan 2 60
    let ps := [payment 7 45 (.atPayment .second),payment 7 40 .absent,payment 8 100 (.atPayment .first)]
    let read := fun cut => (replay file other 0 ps).map (fun es =>
      let rows := es.map Entry.toPosting
      (sumThrough Payment.day Payment.cash cut ps,credited (fun e => e.shares.first) cut rows,
       credited (fun e => e.shares.second) cut rows,sumThrough (fun e : Entry => e.day) Entry.unapplied cut es,
       ((withPostings file other rows).principalParts cut .securedFirstByAgreement).map PrincipalParts.secured))
    read 6 = .ok (0,0,0,0,.ok 50) ∧ read 7 = .ok (85,25,60,0,.ok 25) ∧
      read 8 = .ok (185,100,60,25,.ok 0) := by
  exact ⟨rfl,rfl,rfl⟩

private def proportionalPayment (day amount : Nat) : Payment :=
  ⟨day,amount,⟨.dated 5 5,.securedOtherwise,.securedOtherwise,fun _ => false,.absent⟩⟩

set_option smartUnfolding false in
set_option maxRecDepth 4096 in
private theorem proportion_run : replay file (loan 2 60) 0 [proportionalPayment 7 80,proportionalPayment 8 40] =
    .ok [⟨⟨7,⟨50,30⟩⟩,0⟩,⟨⟨8,⟨25,15⟩⟩,0⟩] := rfl

set_option smartUnfolding false in
set_option maxRecDepth 4096 in
private theorem proportion_failure : replay file (loan 2 60) 0 [proportionalPayment 7 80,proportionalPayment 8 41] =
    .error (.allocation .fractionalUnit) := rfl

set_option smartUnfolding false in
theorem actual_proportions_example :
    let other := loan 2 60
    let first := proportionalPayment 7 80
    let good := [first,proportionalPayment 8 40]
    let bad := [first,proportionalPayment 8 41]
    (replay file other 0 good).map (fun es => es.map (fun e => (e.shares.first,e.shares.second))) =
      .ok [(50,30),(25,15)] ∧ admissiblePayments file other 0 good ∧
      replay file other 0 bad = .error (.allocation .fractionalUnit) ∧
      ¬ admissiblePayments file other 0 bad ∧ ¬ ready file other first := by
  intro other first good bad
  have run : replay file other 0 good =
      .ok [⟨⟨7,⟨50,30⟩⟩,0⟩,⟨⟨8,⟨25,15⟩⟩,0⟩] := proportion_run
  have fail : replay file other 0 bad = .error (.allocation .fractionalUnit) := proportion_failure
  refine ⟨by rw [run]; rfl,(admissible_iff_trace ..).mpr ⟨_,(replay_iff_trace ..).mp run⟩,fail,?_,?_⟩
  · intro admits
    obtain ⟨_,ok,_⟩ := (admissible_iff_unique_replay ..).mp admits
    rw [fail] at ok
    cases ok
  · rintro ⟨_,_,k,selected,fit⟩
    change Except.ok Order.proportional = Except.ok k at selected
    cases Except.ok.inj selected
    have invalid : ¬ PaymentConsistency.History.feasible ⟨⟨100,59⟩,80,.proportional⟩ := by
      intro h
      exact (by decide : ¬ (159 ∣ 80 * 100)) h.2.1
    exact invalid (fit ⟨100,59⟩ (by decide) (by decide))

end Obligations.Audit.PaymentSuretyReplay
