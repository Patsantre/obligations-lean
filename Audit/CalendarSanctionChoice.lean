import Audit.ElectionHistory
import Obligations.DefaultInterestExamples
import Audit.CalendarPaymentSanctions

namespace Obligations.Audit.CalendarSanctionChoice
open Consistency DatedPaymentConsistency PaymentAllocation CalendarPaymentHistory CalendarPaymentSanctions
open Damages Damages.DefaultInterest

variable [DecidableEq K] [DecidableEq P]

/-- Оба варианта относятся к одному остатку долга на дату оценки. -/
def evaluate (c : Case) (events : List Event) (d : Debt K P) (file : File K P)
    (terms : PenaltyTerms K P) (pricing : Pricing K P) (cut known : Surety.Moment) :=
  (replay c ⟨c.balances,0,fun _ => []⟩ (visible cut events)).map fun last =>
    (d.account c last).recovery file terms pricing cut known

theorem alternatives_exact (chosen : Option Sanction) (i p : Unit → Except (DefaultInterest.Issue K) Unit)
    (award : Bool) (branch : Sanction → Except (DefaultInterest.Issue K) (Branch (Balance K)))
    (fine interest : Branch (Balance K)) :
    resolveElection chosen i p award branch = .ok (.choose fine interest) ↔
      chosen = none ∧ i () = .ok () ∧ p () = .ok () ∧ award = false ∧
        branch .penalty = .ok fine ∧ branch .interest = .ok interest := by
  cases chosen with
  | none =>
    cases hi : i () <;> cases hp : p () <;> cases award <;>
      simp [resolveElection,hi,hp,bind,Except.bind,pure,Except.pure,MonadExceptOf.throw]
    cases hf : branch .penalty <;> cases hb : branch .interest <;> simp [hf,hb,Except.bind]
  | some s =>
    cases s <;> cases hi : i () <;> cases hp : p () <;> cases award <;>
      simp [resolveElection,hi,hp,bind,Except.bind,pure,Except.pure,MonadExceptOf.throw] <;>
      split <;> simp

theorem elected_penalty (i p : Unit → Except (DefaultInterest.Issue K) Unit)
    (branch : Sanction → Except (DefaultInterest.Issue K) (Branch (Balance K))) (award : Bool) :
    resolveElection (some .penalty) i p award branch =
      (i ()).bind (fun _ => (branch .penalty).map Recovery.settled) := by
  cases hi : i () <;> cases hf : branch .penalty <;>
    simp [resolveElection,hi,hf,bind,Except.bind,pure,Except.pure,Except.map]

theorem elected_interest (i p : Unit → Except (DefaultInterest.Issue K) Unit)
    (branch : Sanction → Except (DefaultInterest.Issue K) (Branch (Balance K))) (award : Bool) :
    resolveElection (some .interest) i p award branch = (p ()).bind
      (fun _ => if award then .error .penaltyTerms else (branch .interest).map Recovery.settled) := by
  cases hp : p () <;> cases hi : branch .interest <;> cases award <;>
    simp [resolveElection,hp,hi,bind,Except.bind,pure,Except.pure,Except.map,MonadExceptOf.throw]

/-- Если на срезе доступны обе меры, фиксация любой из них при тех же
платежах и судебных документах возвращает в точности предложенную ветвь. -/
theorem settle_offered (i p : Unit → Except (DefaultInterest.Issue K) Unit) (award : Bool)
    (branch : Sanction → Except (DefaultInterest.Issue K) (Branch (Balance K)))
    (offered : resolveElection none i p award branch = .ok (.choose fine interest)) (s : Sanction) :
    resolveElection (some s) i p award branch =
      .ok (.settled (match s with | .penalty => fine | .interest => interest)) := by
  obtain ⟨_,iu,pu,unfiled,fineOk,interestOk⟩ := (alternatives_exact ..).mp offered
  cases s with
  | penalty => simp [elected_penalty,iu,fineOk,Except.map,Except.bind]
  | interest => simp [elected_interest,pu,unfiled,interestOk,Except.map,Except.bind]

/-- Наблюдения одной и той же определившейся меры на разных срезах.
На каждом срезе суммы ветвей могут отличаться вследствие платежей. -/
structure Observation (K : Type) where
  penalty : Branch (Balance K)
  interest : Branch (Balance K)
  accepts : Branch (Balance K) → Bool

def Observation.forSanction (o : Observation K) : Sanction → Branch (Balance K)
  | .penalty => o.penalty
  | .interest => o.interest

def supportedSanctions (rows : List (Observation K)) :=
  [Sanction.penalty,.interest].filter fun s => rows.all fun row => row.accepts (row.forSanction s)

theorem supportedSanctions_exact (rows : List (Observation K)) (s : Sanction) :
    s ∈ supportedSanctions rows ↔ ∀ row ∈ rows, row.accepts (row.forSanction s) = true := by
  cases s <;> simp [supportedSanctions,List.mem_filter,List.all_eq_true]

theorem supported_elections (rows : List (Observation K))
    (i p : Observation K → Unit → Except (DefaultInterest.Issue K) Unit) (award : Observation K → Bool)
    (branch : Observation K → Sanction → Except (DefaultInterest.Issue K) (Branch (Balance K)))
    (offered : ∀ row ∈ rows, resolveElection none (i row) (p row) (award row) (branch row) =
      .ok (.choose row.penalty row.interest)) (s : Sanction) :
    s ∈ supportedSanctions rows ↔ ∀ row ∈ rows, ∃ b,
      resolveElection (some s) (i row) (p row) (award row) (branch row) = .ok (.settled b) ∧
        row.accepts b = true := by
  rw [supportedSanctions_exact]
  have selected (row) (mem : row ∈ rows) :
      resolveElection (some s) (i row) (p row) (award row) (branch row) =
        .ok (.settled (row.forSanction s)) :=
    settle_offered _ _ _ _ (offered row mem) s
  constructor
  · intro accepted row mem
    exact ⟨_,selected row mem,accepted row mem⟩
  · intro realized row mem
    obtain ⟨b,eq,ok⟩ := realized row mem
    rw [selected row mem] at eq
    cases eq
    exact ok

structure DatedObservation (K : Type) extends Observation K where
  cut : Surety.Moment
  known : Surety.Moment

/-- Первая компонента сохраняет выбор по журналу на каждом срезе, в том
числе отсутствие установленного выбора. Вторая проверяет гипотезу одной
меры по всем денежным наблюдениям и установленным волеизъявлениям. -/
def reviewArchive (journal : PenaltyRecovery.Choices K P Sanction) (ref : Ref K P) :
    List (DatedObservation K) → Except (Damages.Issue K) (List (Option Sanction) × List Sanction)
  | [] => .ok ([],[.penalty,.interest])
  | row :: tail => do
    let vote ← journal.atTime ref row.cut row.known
    let (votes,actions) ← reviewArchive journal ref tail
    return (vote :: votes,actions.filter fun s =>
      (vote == none || vote == some s) && row.accepts (row.forSanction s))

theorem reviewArchive_exact (journal : PenaltyRecovery.Choices K P Sanction) (ref : Ref K P)
    (rows : List (DatedObservation K)) (votes : List (Option Sanction)) (actions : List Sanction)
    (read : reviewArchive journal ref rows = .ok (votes,actions)) :
    rows.map (fun row => journal.atTime ref row.cut row.known) = votes.map Except.ok ∧
    ∀ s, s ∈ actions ↔ ∀ row ∈ rows, ∃ vote, journal.atTime ref row.cut row.known = .ok vote ∧
      (vote = none ∨ vote = some s) ∧ row.accepts (row.forSanction s) = true := by
  induction rows generalizing votes actions with
  | nil =>
    cases read
    constructor
    · rfl
    · intro s; cases s <;> simp
  | cons row tail ih =>
    cases first : journal.atTime ref row.cut row.known with
    | error => simp [reviewArchive,first,bind,Except.bind] at read
    | ok vote =>
      cases rest : reviewArchive journal ref tail with
      | error => simp [reviewArchive,first,rest,bind,Except.bind] at read
      | ok pair =>
        obtain ⟨prior,possible⟩ := pair
        simp only [reviewArchive,first,rest,bind,Except.bind,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at read
        obtain ⟨rfl,rfl⟩ := read
        obtain ⟨history,exactActions⟩ := ih _ _ rest
        constructor
        · simp only [List.map_cons,first,history]
        · intro s
          cases vote <;> simp [List.mem_filter,exactActions,List.forall_mem_cons,first,and_comm,and_left_comm]

theorem reviewArchive_succeeds (journal : PenaltyRecovery.Choices K P Sanction) (ref : Ref K P)
    (rows : List (DatedObservation K)) :
    (∃ result, reviewArchive journal ref rows = .ok result) ↔
      ∀ row ∈ rows, ∃ vote, journal.atTime ref row.cut row.known = .ok vote := by
  induction rows with
  | nil => simp [reviewArchive]
  | cons row tail ih =>
    rw [List.forall_mem_cons,← ih]
    cases first : journal.atTime ref row.cut row.known <;> cases rest : reviewArchive journal ref tail <;>
      simp [reviewArchive,first,rest,bind,Except.bind,pure,Except.pure]

theorem recovery_settles_offered (a : DefaultInterest.Account K P) (f : File K P)
    (terms : PenaltyTerms K P) (p : Pricing K P) (cut known : Surety.Moment)
    (prior chosen : PenaltyRecovery.Choices K P Sanction) (s : Sanction)
    (offered : a.recovery f {terms with choices := some prior} p cut known = .ok (.choose fine interest))
    (vote : chosen.atTime a.ref cut known = .ok (some s)) :
    a.recovery f {terms with choices := some chosen} p cut known =
      .ok (.settled (match s with | .penalty => fine | .interest => interest)) := by
  cases basis : a.recoveryBasis f {terms with choices := none} p cut known with
  | error => simp [DefaultInterest.Account.recovery,basis,bind,Except.bind] at offered
  | ok outcome =>
    cases outcome with
    | fixed b => simp [DefaultInterest.Account.recovery,basis,bind,Except.bind,pure,Except.pure] at offered
    | alternatives branch =>
      cases first : prior.atTime a.ref cut known with
      | error => simp [DefaultInterest.Account.recovery,basis,first,bind,Except.bind,Except.mapError] at offered
      | ok v =>
        simp only [DefaultInterest.Account.recovery,basis,Option.getD,bind,Except.bind,first,vote,Except.mapError] at offered ⊢
        obtain ⟨eq,_,_,_,_,_⟩ := (alternatives_exact ..).mp offered
        subst v
        cases s <;> exact settle_offered _ _ _ _ offered _

theorem recovery_reports_journal_error (a : DefaultInterest.Account K P) (f : File K P)
    (terms : PenaltyTerms K P) (p : Pricing K P) (cut known : Surety.Moment)
    (prior revised : PenaltyRecovery.Choices K P Sanction)
    (offered : a.recovery f {terms with choices := some prior} p cut known = .ok (.choose fine interest))
    (failure : revised.atTime a.ref cut known = .error issue) :
    a.recovery f {terms with choices := some revised} p cut known = .error (.damages issue) := by
  cases basis : a.recoveryBasis f {terms with choices := none} p cut known with
  | error => simp [DefaultInterest.Account.recovery,basis,bind,Except.bind] at offered
  | ok outcome =>
    cases outcome with
    | fixed b => simp [DefaultInterest.Account.recovery,basis,bind,Except.bind,pure,Except.pure] at offered
    | alternatives => simp [DefaultInterest.Account.recovery,basis,failure,bind,Except.bind,Except.mapError]

theorem recovery_election_congr (a : DefaultInterest.Account K P) (f : File K P)
    (terms : PenaltyTerms K P) (p : Pricing K P) (cut known : Surety.Moment)
    (left right : PenaltyRecovery.Choices K P Sanction)
    (same : left.atTime a.ref cut known = right.atTime a.ref cut known) :
    a.recovery f {terms with choices := some left} p cut known =
      a.recovery f {terms with choices := some right} p cut known := by
  dsimp only [DefaultInterest.Account.recovery,Option.getD]
  simp only [same]

private theorem offered_requires_open_journal (a : DefaultInterest.Account K P) (f : File K P)
    (terms : PenaltyTerms K P) (p : Pricing K P) (cut known : Surety.Moment)
    (journal : PenaltyRecovery.Choices K P Sanction)
    (offered : a.recovery f {terms with choices := some journal} p cut known = .ok (.choose fine interest)) :
    journal.atTime a.ref cut known = .ok none := by
  cases basis : a.recoveryBasis f {terms with choices := none} p cut known with
  | error => simp [DefaultInterest.Account.recovery,basis,bind,Except.bind] at offered
  | ok outcome =>
    cases outcome with
    | fixed b => simp [DefaultInterest.Account.recovery,basis,bind,Except.bind,pure,Except.pure] at offered
    | alternatives branch =>
      cases first : journal.atTime a.ref cut known with
      | error => simp [DefaultInterest.Account.recovery,basis,first,bind,Except.bind,Except.mapError] at offered
      | ok v =>
        simp only [DefaultInterest.Account.recovery,basis,Option.getD,bind,Except.bind,first,Except.mapError] at offered
        rw [((alternatives_exact ..).mp offered).1]

/-- Неполученный выбор сохраняет обе ветви, установленный оставляет одну. -/
def outcomeAtVote (fine interest : Branch (Balance K)) : Option Sanction → Recovery (Balance K)
  | none => .choose fine interest
  | some .penalty => .settled fine
  | some .interest => .settled interest

theorem evaluate_revised_journal (c : Case) (events : List Event) (d : Debt K P) (f : File K P)
    (terms : PenaltyTerms K P) (p : Pricing K P) (cut known : Surety.Moment)
    (prior revised : PenaltyRecovery.Choices K P Sanction)
    (offered : evaluate c events d f {terms with choices := some prior} p cut known =
      .ok (.ok (.choose fine interest))) :
    let ref : Ref K P := ⟨d.contract,d.duty,d.episode,d.debtor,d.creditor,
      ⟨max d.opened (CalendarPaymentInterest.dueDay c d.side) + 1,0⟩⟩
    evaluate c events d f {terms with choices := some revised} p cut known =
      .ok (((revised.atTime ref cut known).mapError DefaultInterest.Issue.damages).map (outcomeAtVote fine interest)) := by
  intro ref
  unfold evaluate at offered ⊢
  cases run : replay c ⟨c.balances,0,fun _ => []⟩ (visible cut events) with
  | error => simp [run,Except.map] at offered
  | ok last =>
    simp only [run,Except.map,Except.ok.injEq] at offered ⊢
    let a := d.account c last
    cases read : revised.atTime ref cut known with
    | error err => exact recovery_reports_journal_error a f terms p _ _ prior revised offered read
    | ok vote =>
      cases vote with
      | none =>
        have same := (offered_requires_open_journal a f terms p _ _ prior offered).trans read.symm
        exact (recovery_election_congr a f terms p _ _ prior revised same).symm.trans offered
      | some s => cases s <;> exact recovery_settles_offered a f terms p _ _ prior revised _ offered read

/-- В публичном календарном расчёте та же проводка и те же документы
определяют выбранную ветвь после установления волеизъявления. -/
theorem evaluate_settles_offered (c : Case) (events : List Event) (d : Debt K P) (f : File K P)
    (terms : PenaltyTerms K P) (p : Pricing K P) (cut known : Surety.Moment)
    (prior chosen : PenaltyRecovery.Choices K P Sanction) (s : Sanction)
    (offered : evaluate c events d f {terms with choices := some prior} p cut known =
      .ok (.ok (.choose fine interest)))
    (vote : chosen.atTime ⟨d.contract,d.duty,d.episode,d.debtor,d.creditor,
      ⟨max d.opened (CalendarPaymentInterest.dueDay c d.side) + 1,0⟩⟩ cut known = .ok (some s)) :
    evaluate c events d f {terms with choices := some chosen} p cut known =
      .ok (.ok (.settled (match s with | .penalty => fine | .interest => interest))) := by
  unfold evaluate at offered ⊢
  cases run : replay c ⟨c.balances,0,fun _ => []⟩ (visible cut events) with
  | error => simp [run,Except.map] at offered
  | ok last =>
    simp only [run,Except.map,Except.ok.injEq] at offered ⊢
    cases s <;> exact recovery_settles_offered (d.account c last) f terms p cut known prior chosen _ offered vote

/-- Единая гипотеза о мере совместима с выписками и основным расчётом также
при разных состояниях журнала на разных срезах. Для ранней выписки
с открытым выбором расчёт сохраняет обе предложенные ветви. -/
theorem archive_mixed_evaluation_exact (c : Case) (events : List Event) (d : Debt K P) (f : File K P)
    (terms : PenaltyTerms K P) (p : Pricing K P) (prior revised : PenaltyRecovery.Choices K P Sanction)
    (rows : List (DatedObservation K)) (s : Sanction)
    (offered : ∀ row ∈ rows, evaluate c events d f {terms with choices := some prior} p row.cut row.known =
      .ok (.ok (.choose row.penalty row.interest))) :
    let ref : Ref K P := ⟨d.contract,d.duty,d.episode,d.debtor,d.creditor,
      ⟨max d.opened (CalendarPaymentInterest.dueDay c d.side) + 1,0⟩⟩
    ∀ votes actions, reviewArchive revised ref rows = .ok (votes,actions) →
      (s ∈ actions ↔ ∀ row ∈ rows, ∃ vote, revised.atTime ref row.cut row.known = .ok vote ∧
        (vote = none ∨ vote = some s) ∧ row.accepts (row.forSanction s) = true ∧
        evaluate c events d f {terms with choices := some revised} p row.cut row.known =
          .ok (.ok (outcomeAtVote row.penalty row.interest vote))) := by
  intro ref votes actions read
  rw [(reviewArchive_exact revised ref rows votes actions read).2 s]
  constructor
  · intro valid row mem
    obtain ⟨vote,record,allowed,observed⟩ := valid row mem
    have result := evaluate_revised_journal c events d f terms p row.cut row.known prior revised (offered row mem)
    refine ⟨vote,record,allowed,observed,?_⟩
    dsimp only at result
    rw [record] at result
    exact result
  · intro valid row mem
    obtain ⟨vote,record,allowed,observed,_⟩ := valid row mem
    exact ⟨vote,record,allowed,observed⟩

structure Statement (K : Type) where
  cut : Surety.Moment
  known : Surety.Moment
  accepts : Branch (Balance K) → Bool

inductive PreparationIssue (K : Type) where
  | payment (reason : Unresolved)
  | recovery (reason : DefaultInterest.Issue K)
  | settled (amounts : Branch (Balance K))

def Statement.read (q : Statement K) (c : Case) (events : List Event) (d : Debt K P) (f : File K P)
    (terms : PenaltyTerms K P) (p : Pricing K P) : Except (PreparationIssue K) (DatedObservation K) :=
  match evaluate c events d f terms p q.cut q.known with
  | .error e => .error (.payment e)
  | .ok (.error e) => .error (.recovery e)
  | .ok (.ok (.settled b)) => .error (.settled b)
  | .ok (.ok (.choose fine interest)) => .ok ⟨⟨fine,interest,q.accepts⟩,q.cut,q.known⟩

def prepareStatements (read : Statement K → Except (PreparationIssue K) (DatedObservation K)) :
    List (Statement K) → Except (PreparationIssue K) (List (DatedObservation K))
  | [] => .ok []
  | q :: tail => do
    let row ← read q
    return row :: (← prepareStatements read tail)

private theorem prepared_member (read : Statement K → Except (PreparationIssue K) (DatedObservation K))
    (qs : List (Statement K)) (ready : prepareStatements read qs = .ok rows) :
    ∀ row, row ∈ rows ↔ ∃ q ∈ qs, read q = .ok row := by
  induction qs generalizing rows with
  | nil => cases ready; simp
  | cons q qs ih =>
    cases h : read q with
    | error => simp [prepareStatements,h,bind,Except.bind] at ready
    | ok r =>
      cases t : prepareStatements read qs with
      | error => simp [prepareStatements,h,t,bind,Except.bind] at ready
      | ok rest =>
        simp only [prepareStatements,h,t,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at ready
        subst rows
        intro row
        simp [List.mem_cons,ih t,h,or_and_right,exists_or,eq_comm]

/-- Если денежная выписка уже определена, подготовка возвращает полученный
результат. Каждая строка успешной подготовки происходит из основного расчёта. -/
theorem prepared_archive_exact (c : Case) (events : List Event) (d : Debt K P) (f : File K P)
    (terms : PenaltyTerms K P) (p : Pricing K P) (prior revised : PenaltyRecovery.Choices K P Sanction)
    (qs : List (Statement K)) (s : Sanction)
    (ready : prepareStatements (fun q => q.read c events d f {terms with choices := some prior} p) qs = .ok rows) :
    let ref : Ref K P := ⟨d.contract,d.duty,d.episode,d.debtor,d.creditor,
      ⟨max d.opened (CalendarPaymentInterest.dueDay c d.side) + 1,0⟩⟩
    ∀ votes actions, reviewArchive revised ref rows = .ok (votes,actions) →
      (s ∈ actions ↔ ∀ row ∈ rows, ∃ vote, revised.atTime ref row.cut row.known = .ok vote ∧
        (vote = none ∨ vote = some s) ∧ row.accepts (row.forSanction s) = true ∧
        evaluate c events d f {terms with choices := some revised} p row.cut row.known =
          .ok (.ok (outcomeAtVote row.penalty row.interest vote))) := by
  apply archive_mixed_evaluation_exact c events d f terms p prior revised rows s
  intro row mem
  obtain ⟨q,_,fromCase⟩ := (prepared_member _ _ ready row).mp mem
  unfold Statement.read at fromCase
  split at fromCase <;> try contradiction
  cases fromCase
  assumption

def reviewStatements (c : Case) (events : List Event) (d : Debt K P) (f : File K P)
    (terms : PenaltyTerms K P) (p : Pricing K P) (prior revised : PenaltyRecovery.Choices K P Sanction)
    (qs : List (Statement K)) :=
  (prepareStatements (fun q => q.read c events d f {terms with choices := some prior} p) qs).map
    (reviewArchive revised ⟨d.contract,d.duty,d.episode,d.debtor,d.creditor,
      ⟨max d.opened (CalendarPaymentInterest.dueDay c d.side) + 1,0⟩⟩)

theorem prepareStatements_succeeds (c : Case) (events : List Event) (d : Debt K P) (f : File K P)
    (terms : PenaltyTerms K P) (p : Pricing K P) (qs : List (Statement K)) :
    (∃ rows, prepareStatements (fun q => q.read c events d f terms p) qs = .ok rows) ↔
      ∀ q ∈ qs, ∃ fine interest, evaluate c events d f terms p q.cut q.known = .ok (.ok (.choose fine interest)) := by
  induction qs with
  | nil => simp [prepareStatements]
  | cons q qs ih =>
    rw [List.forall_mem_cons,← ih]
    rw [prepareStatements]
    cases prepareStatements (fun q => q.read c events d f terms p) qs <;>
      cases run : evaluate c events d f terms p q.cut q.known with
      | error => simp [Statement.read,run,bind,Except.bind]
      | ok result =>
        cases result with
        | error => simp [Statement.read,run,bind,Except.bind]
        | ok recovery => cases recovery <;> simp [Statement.read,run,bind,Except.bind,pure,Except.pure]

theorem reviewStatements_exact (c : Case) (events : List Event) (d : Debt K P) (f : File K P)
    (terms : PenaltyTerms K P) (p : Pricing K P) (prior revised : PenaltyRecovery.Choices K P Sanction)
    (qs : List (Statement K)) (s : Sanction)
    (run : reviewStatements c events d f terms p prior revised qs = .ok (.ok (votes,actions))) :
    let ref : Ref K P := ⟨d.contract,d.duty,d.episode,d.debtor,d.creditor,
      ⟨max d.opened (CalendarPaymentInterest.dueDay c d.side) + 1,0⟩⟩
    s ∈ actions ↔ ∀ q ∈ qs, ∃ fine interest vote,
      evaluate c events d f {terms with choices := some prior} p q.cut q.known = .ok (.ok (.choose fine interest)) ∧
      revised.atTime ref q.cut q.known = .ok vote ∧ (vote = none ∨ vote = some s) ∧
      q.accepts ((Observation.mk fine interest q.accepts).forSanction s) = true ∧
      evaluate c events d f {terms with choices := some revised} p q.cut q.known =
        .ok (.ok (outcomeAtVote fine interest vote)) := by
  intro ref
  cases ready : prepareStatements (fun q => q.read c events d f {terms with choices := some prior} p) qs with
  | error => simp [reviewStatements,ready,Except.map] at run
  | ok rows =>
    simp only [reviewStatements,ready,Except.map,Except.ok.injEq] at run
    rw [prepared_archive_exact c events d f terms p prior revised qs s ready votes actions run]
    have member := prepared_member _ _ ready
    constructor
    · intro valid q hq
      obtain ⟨fine,interest,offered⟩ := (prepareStatements_succeeds ..).mp ⟨rows,ready⟩ q hq
      let row : DatedObservation K := ⟨⟨fine,interest,q.accepts⟩,q.cut,q.known⟩
      have inside := (member row).mpr ⟨q,hq,by simp [Statement.read,offered,row]⟩
      obtain ⟨vote,record,ok⟩ := valid row inside
      exact ⟨fine,interest,vote,offered,record,ok⟩
    · intro valid row hr
      obtain ⟨q,hq,read⟩ := (member row).mp hr
      obtain ⟨fine,interest,vote,offered,record,ok⟩ := valid q hq
      simp only [Statement.read,offered,Except.ok.injEq] at read
      subst row
      exact ⟨vote,record,ok⟩

/-- Общая книга платежей для всех выписок. Время осведомлённости влияет
на выбор меры, а состояние книги определяется срезом платежей. -/
theorem review_payment_history_exact (c : Case) (events : List Event) (d : Debt K P) (f : File K P)
    (terms : PenaltyTerms K P) (p : Pricing K P) (prior revised : PenaltyRecovery.Choices K P Sanction)
    (qs : List (Statement K)) (s : Sanction)
    (run : reviewStatements c events d f terms p prior revised qs = .ok (.ok (votes,actions))) :
    let start : Book := ⟨c.balances,0,fun _ => []⟩
    let ref : Ref K P := ⟨d.contract,d.duty,d.episode,d.debtor,d.creditor,
      ⟨max d.opened (CalendarPaymentInterest.dueDay c d.side) + 1,0⟩⟩
    s ∈ actions ↔ ∃ books : Surety.Moment → Book, ∀ q ∈ qs,
      let es := visible q.cut events
      let last := books q.cut
      let account := d.account c last
      Trace c start es last ∧
      last.remaining.total + (es.map Event.amount).foldr Nat.add 0 = c.balances.total + last.unapplied ∧
      (CalendarPaymentInterest.chronological es → ∀ day,
        CalendarPaymentInterest.dailyBase c d.side d.opened es day = .ok (account.incident.breachOn day)) ∧
      ∃ fine interest vote,
        account.recovery f {terms with choices := some prior} p q.cut q.known = .ok (.choose fine interest) ∧
        revised.atTime ref q.cut q.known = .ok vote ∧ (vote = none ∨ vote = some s) ∧
        q.accepts ((Observation.mk fine interest q.accepts).forSanction s) = true ∧
        account.recovery f {terms with choices := some revised} p q.cut q.known =
          .ok (outcomeAtVote fine interest vote) := by
  intro start ref
  have criterion := reviewStatements_exact c events d f terms p prior revised qs s run
  dsimp only at criterion
  rw [criterion]
  constructor
  · intro accepted
    let books := fun cut => (replay c start (visible cut events)).toOption.getD start
    refine ⟨books,?_⟩
    intro q member
    obtain ⟨fine,interest,vote,before,record,allowed,ok,after⟩ := accepted q member
    cases h : replay c start (visible q.cut events) with
    | error err => simp [evaluate,show (⟨c.balances,0,fun _ => []⟩ : Book) = start from rfl,h,Except.map] at before
    | ok last =>
      have trace := (replay_exact ..).mp h
      have actual : books q.cut = last := by simp [books,h,Except.toOption]
      dsimp only
      rw [actual]
      refine ⟨trace,by simpa [start] using CalendarPaymentHistory.conserves trace,
        fun ordered day => CalendarPaymentInterest.dailyBase_exact c d.side d.contract d.duty d.episode
          d.currency d.district d.debtor d.creditor d.opened d.horizon d.rates d.liability trace ordered day,
        fine,interest,vote,?_,record,allowed,ok,?_⟩
      all_goals simp only [evaluate,show (⟨c.balances,0,fun _ => []⟩ : Book) = start from rfl,h,Except.map,
        Except.ok.injEq] at before after
      · exact before
      · exact after
  · rintro ⟨books,all⟩ q mem
    obtain ⟨trace,_,_,fine,interest,vote,before,record,allowed,ok,after⟩ := all q mem
    have replayed := (replay_exact ..).mpr trace
    refine ⟨fine,interest,vote,?_,record,allowed,ok,?_⟩ <;>
      simp only [evaluate,show (⟨c.balances,0,fun _ => []⟩ : Book) = start from rfl,replayed,Except.map,Except.ok.injEq]
    · exact before
    · exact after

/-- Книги принятых выписок образуют одну последовательность проводок:
любой поздний расчёт продолжается с остатка ранней выписки, включая
срезы внутри одного дня. -/
theorem review_interval_history (c : Case) (events : List Event) (d : Debt K P) (f : File K P)
    (terms : PenaltyTerms K P) (p : Pricing K P) (prior revised : PenaltyRecovery.Choices K P Sanction)
    (qs : List (Statement K)) (s : Sanction) (start : Surety.Moment)
    (ordered : PaymentHistoryConsistency.orderedFrom start (events.map (toReceipt c)))
    (run : reviewStatements c events d f terms p prior revised qs = .ok (.ok (votes,actions)))
    (accepted : s ∈ actions) :
    ∃ books : Surety.Moment → Book,
      (∀ q ∈ qs, ∃ fine interest vote,
        let a := d.account c (books q.cut)
        a.recovery f {terms with choices := some prior} p q.cut q.known = .ok (.choose fine interest) ∧
        revised.atTime a.ref q.cut q.known = .ok vote ∧ (vote = none ∨ vote = some s) ∧
        q.accepts ((Observation.mk fine interest q.accepts).forSanction s) = true ∧
        a.recovery f {terms with choices := some revised} p q.cut q.known = .ok (outcomeAtVote fine interest vote)) ∧
      ∀ early ∈ qs, ∀ late ∈ qs, late.cut.before early.cut = false →
        let extra := betweenCuts early.cut late.cut events
        let first := books early.cut
        let last := books late.cut
        Trace c first extra last ∧
        last.remaining.total + (extra.map Event.amount).foldr Nat.add 0 + first.unapplied =
          first.remaining.total + last.unapplied := by
  have criterion := review_payment_history_exact c events d f terms p prior revised qs s run
  obtain ⟨books,rows⟩ := criterion.mp accepted
  refine ⟨books,fun q hq => (rows q hq).2.2.2,?_⟩
  intro early he late hl advances
  have interval := trace_between c events start early.cut late.cut ordered advances
    (rows early he).1 (rows late hl).1
  exact ⟨interval,conserves interval⟩

/-- Распределение по двум долгам восстанавливается и тогда, когда наблюдения
о санкции исключили все меры. Для заданных книг и квитанций оно единственно. -/
theorem review_receipt_credits (c : Case) (events : List Event) (d : Debt K P) (f : File K P)
    (terms : PenaltyTerms K P) (p : Pricing K P) (prior revised : PenaltyRecovery.Choices K P Sanction)
    (qs : List (Statement K)) (start : Surety.Moment)
    (ordered : PaymentHistoryConsistency.orderedFrom start (events.map (toReceipt c)))
    (run : reviewStatements c events d f terms p prior revised qs = .ok result) :
    ∃ books : Surety.Moment → Book,
      (∀ q ∈ qs, Trace c ⟨c.balances,0,fun _ => []⟩ (visible q.cut events) (books q.cut)) ∧
      ∀ early ∈ qs, ∀ late ∈ qs, late.cut.before early.cut = false →
        let explains := CreditsExplain (books early.cut) (books late.cut) (betweenCuts early.cut late.cut events)
        ∃ lines, explains lines ∧ ∀ other, explains other → other = lines := by
  let opening : Book := ⟨c.balances,0,fun _ => []⟩
  let books := fun cut => (replay c opening (visible cut events)).toOption.getD opening
  cases prepared : prepareStatements (fun q => q.read c events d f {terms with choices := some prior} p) qs with
  | error => simp [reviewStatements,prepared,Except.map] at run
  | ok rows =>
    have trace (q) (mem : q ∈ qs) : Trace c opening (visible q.cut events) (books q.cut) := by
      obtain ⟨fine,interest,offered⟩ := (prepareStatements_succeeds ..).mp ⟨rows,prepared⟩ q mem
      cases h : replay c opening (visible q.cut events) with
      | error => simp [evaluate,show (⟨c.balances,0,fun _ => []⟩ : Book) = opening from rfl,h,Except.map] at offered
      | ok last => simpa [books,h,Except.toOption] using (replay_exact ..).mp h
    refine ⟨books,trace,?_⟩
    intro early he late hl advances
    obtain ⟨lines,valid⟩ := trace_credits (trace_between c events start early.cut late.cut ordered advances
      (trace early he) (trace late hl))
    exact ⟨lines,valid,fun _ other => credits_unique other valid⟩

/-- Когда журнал установил одну меру на всех проверяемых срезах, сверка
архива равносильна проверке результатов основного календарного расчёта. -/
theorem archive_evaluation_exact (c : Case) (events : List Event) (d : Debt K P) (f : File K P)
    (terms : PenaltyTerms K P) (p : Pricing K P) (prior chosen : PenaltyRecovery.Choices K P Sanction)
    (rows : List (DatedObservation K)) (s : Sanction)
    (offered : ∀ row ∈ rows, evaluate c events d f {terms with choices := some prior} p row.cut row.known =
      .ok (.ok (.choose row.penalty row.interest))) :
    let ref : Ref K P := ⟨d.contract,d.duty,d.episode,d.debtor,d.creditor,
      ⟨max d.opened (CalendarPaymentInterest.dueDay c d.side) + 1,0⟩⟩
    (∀ row ∈ rows, chosen.atTime ref row.cut row.known = .ok (some s)) →
    ∀ votes actions, reviewArchive chosen ref rows = .ok (votes,actions) →
      (s ∈ actions ↔ ∀ row ∈ rows, ∃ b,
        evaluate c events d f {terms with choices := some chosen} p row.cut row.known = .ok (.ok (.settled b)) ∧
        row.accepts b = true) := by
  intro ref determined votes actions read
  rw [(reviewArchive_exact chosen ref rows votes actions read).2 s]
  have result (row) (mem : row ∈ rows) :
      evaluate c events d f {terms with choices := some chosen} p row.cut row.known =
        .ok (.ok (.settled (row.forSanction s))) := by
    cases s <;> exact evaluate_settles_offered _ _ _ _ _ _ _ _ prior chosen _ (offered row mem) (determined row mem)
  constructor
  · intro valid row mem
    exact ⟨_,result row mem,(valid row mem).choose_spec.2.2⟩
  · intro valid row mem
    obtain ⟨b,eq,accepted⟩ := valid row mem
    rw [result row mem] at eq
    cases eq
    exact ⟨some s,determined row mem,Or.inr rfl,accepted⟩

theorem evaluate_election_congr (c : Case) (events : List Event) (d : Debt K P) (f : File K P)
    (terms : PenaltyTerms K P) (p : Pricing K P) (cut known : Surety.Moment)
    (left right : PenaltyRecovery.Choices K P Sanction)
    (same : left.atTime ⟨d.contract,d.duty,d.episode,d.debtor,d.creditor,
      ⟨max d.opened (CalendarPaymentInterest.dueDay c d.side) + 1,0⟩⟩ cut known =
      right.atTime ⟨d.contract,d.duty,d.episode,d.debtor,d.creditor,
      ⟨max d.opened (CalendarPaymentInterest.dueDay c d.side) + 1,0⟩⟩ cut known) :
    evaluate c events d f {terms with choices := some left} p cut known =
      evaluate c events d f {terms with choices := some right} p cut known := by
  unfold evaluate
  cases replay c ⟨c.balances,0,fun _ => []⟩ (visible cut events) with
  | error => rfl
  | ok last => exact congrArg Except.ok (recovery_election_congr (d.account c last) f terms p _ _ _ _ same)

/-- Во всём денежном расчёте допускаются любой порядок и любое число
копий одной записи. Посторонние декларации сверять не требуется. -/
theorem evaluate_history_invariant (c : Case) (events : List Event) (d : Debt K P) (f : File K P)
    (terms : PenaltyTerms K P) (p : Pricing K P) (cut known : Surety.Moment)
    (left right : PenaltyRecovery.Choices K P Sanction)
    (complete : left.completeThrough.before cut = right.completeThrough.before cut) :
    let ref : Ref K P := ⟨d.contract,d.duty,d.episode,d.debtor,d.creditor,
      ⟨max d.opened (CalendarPaymentInterest.dueDay c d.side) + 1,0⟩⟩
    (∀ e, ElectionHistory.belongs ref cut e = true → (e ∈ left.history ↔ e ∈ right.history)) →
      evaluate c events d f {terms with choices := some left} p cut known =
        evaluate c events d f {terms with choices := some right} p cut known := by
  intro ref rows
  apply evaluate_election_congr
  exact ElectionHistory.atTime_invariant left right ref cut known complete rows

/-- Два продолжения полного архива могут содержать разные последующие
волеизъявления. Если мера уже определена, оба продолжения дают одинаковый
расчёт на новом срезе при одной и той же ведомости платежей. -/
theorem continued_elections (c : Case) (events : List Event) (d : Debt K P) (f : File K P)
    (terms : PenaltyTerms K P) (pricing : Pricing K P) (old cut k₁ known : Surety.Moment)
    (prior left right : PenaltyRecovery.Choices K P Sanction) (action : Sanction)
    (advance : cut.before old = false) (knowledge : known.before k₁ = false)
    (clock : known.before cut = false) :
    let ref : Ref K P := ⟨d.contract,d.duty,d.episode,d.debtor,d.creditor,
      ⟨max d.opened (CalendarPaymentInterest.dueDay c d.side) + 1,0⟩⟩
    prior.atTime ref old k₁ = .ok (some action) →
    (∀ journal ∈ [left,right], journal.completeThrough.before cut = false ∧
      (journal.history.filter (ElectionHistory.belongs ref cut)).any
        (PenaltyRecovery.Election.invalidChronology known) = false ∧
      ∀ e, ElectionHistory.belongs ref old e = true → (e ∈ prior.history ↔ e ∈ journal.history)) →
    evaluate c events d f {terms with choices := some left} pricing cut known =
      evaluate c events d f {terms with choices := some right} pricing cut known := by
  intro ref chosen logs
  have move (journal) (member : journal ∈ [left,right]) := by
    obtain ⟨full,dates,rows⟩ := logs journal member
    exact ElectionHistory.persists prior journal ref old cut k₁ known action advance knowledge clock full rows dates chosen
  apply evaluate_election_congr
  exact (move left (.head _)).trans (move right (.tail _ (.head _))).symm

section Examples
open DefaultInterestExamples (historicSupply supplyLosses)

private def due := historicSupply.ref.occurred.day - 1
private def sale : Case := ⟨{},⟨due-1,1,by decide⟩,⟨due,7,by decide⟩,
  .unsecured,.unsecured,.absent,⟨36600000,100⟩,0⟩
private def debt : Debt String String :=
  let a := historicSupply
  ⟨.first,a.ref.contract,a.ref.duty,a.ref.episode,a.currency,a.district,a.ref.debtor,a.ref.creditor,
    due-1,a.completeThrough,a.rates,fun _ => .liable⟩
private def payments : List Event :=
  [⟨⟨due+3,24⟩,18300000,.atPayment .first⟩,⟨⟨due+4,24⟩,18300000,.atPayment .first⟩]
private def vote (s : Sanction) (day : Nat) : PenaltyRecovery.Election String String Sanction :=
  ⟨historicSupply.ref,historicSupply.ref.creditor,s,⟨day,0⟩,.decided true ⟨day,0⟩⟩
private def terms (votes : List (PenaltyRecovery.Election String String Sanction)) : PenaltyTerms String String :=
  {clause := some {
      debtId := historicSupply.ref.duty,form := .signedDocument,
      agreedForThisBreach := true,tariff := {fine := 10000}}
   relation := some ⟨historicSupply.ref,.agreement "выбор меры",.choice,.decided true ⟨due,0⟩⟩
   choices := some ⟨⟨due+7,24⟩,votes⟩}
private def read (votes : List (PenaltyRecovery.Election String String Sanction)) (file := supplyLosses) :=
  evaluate sale payments debt file (terms votes) {} ⟨due+4,24⟩ ⟨due+7,24⟩
private def fineBranch : Branch (Balance String) := ⟨.ok 0,.payable (.ok 10000) (.ok 40000)⟩
private def interestBranch : Branch (Balance String) := ⟨.ok 30790,.payable (.ok 0) (.ok 19210)⟩

private def totals : Branch (Balance String) → Option (Nat × Nat × Nat)
  | ⟨.ok i,.payable (.ok p) (.ok d)⟩ => some (i,p,d)
  | _ => none

private def offersBoth (votes : List (PenaltyRecovery.Election String String Sanction)) := Id.run do
  let .ok (.ok (.choose p i)) := read votes | return false
  return totals p == totals fineBranch && totals i == totals interestBranch

#guard offersBoth []
#guard offersBoth [vote .penalty (due+5)]
private def firstVote := match read [vote .penalty (due+3),vote .interest (due+1)] with
  | .ok (.ok (.settled b)) => totals b == totals interestBranch
  | _ => false
private def contested := read [vote .penalty (due+1),vote .interest (due+1)] matches .ok (.error (.damages .conflictingElections))
private def incompatible := read [vote .penalty (due+1)] {supplyLosses with receipts :=
    [⟨historicSupply.ref,"оплата процентов",historicSupply.currency,⟨due+3,0⟩,⟨due+3,0⟩,.paidInterest395,100⟩]}
    matches .ok (.error (.damages .incompatibleCredit))

#guard firstVote && contested && incompatible

private def duplicated := read [vote .interest (due+1),vote .penalty (due+3),vote .interest (due+1)]
private def backwards := read [vote .interest (due+1),vote .penalty (due+1),vote .interest (due+1)]
private def settledInterest := match duplicated with
  | .ok (.ok (.settled b)) => totals b == totals interestBranch
  | _ => false
private def stillConflicted := backwards matches .ok (.error (.damages .conflictingElections))
#guard settledInterest && stillConflicted

private def datedRow (day : Nat) (test : Nat × Nat × Nat → Bool) : Option (Observation String) := do
  let .ok (.ok (.choose fine interest)) :=
    evaluate sale payments debt supplyLosses (terms []) {} ⟨day,24⟩ ⟨due+7,24⟩ | none
  return ⟨fine,interest,fun b => ((totals b).map test).getD false⟩

private def supportedAcrossDates (early late : Nat × Nat × Nat → Bool) := do
  let first ← datedRow (due+3) early
  let second ← datedRow (due+4) late
  return supportedSanctions [first,second]

#guard supportedAcrossDates (fun _ => true) (fun _ => true) == some [.penalty,.interest]
#guard supportedAcrossDates (fun x => x.1 > 0) (fun x => x == (30790,0,19210)) == some [.interest]
#guard supportedAcrossDates (fun x => x.1 > 0) (fun x => x == (0,10000,40000)) == some []

private def auditVotes (history : List (PenaltyRecovery.Election String String Sanction)) := do
  let qs : List (Statement String) := [⟨⟨due+3,24⟩,⟨due+7,24⟩,fun _ => true⟩,
    ⟨⟨due+4,24⟩,⟨due+7,24⟩,fun b => totals b == some (30790,0,19210)⟩]
  reviewStatements sale payments debt supplyLosses (terms []) {}
    ⟨⟨due+7,24⟩,[]⟩ ⟨⟨due+7,24⟩,history⟩ qs

private def unrecorded := auditVotes [] matches .ok (.ok ([none,none],[.interest]))
private def confirmedLater := auditVotes [vote .interest (due+4)] matches .ok (.ok ([none,some .interest],[.interest]))
private def inconsistentAmount := auditVotes [vote .penalty (due+4)] matches .ok (.ok ([none,some .penalty],[]))
private def conflictingJournal := auditVotes [vote .penalty (due+4),vote .interest (due+4)] matches .ok (.error .conflictingElections)
#guard unrecorded && confirmedLater && inconsistentAmount && conflictingJournal

private def datedSelection (day : Nat) :=
  evaluate sale payments debt supplyLosses (terms [vote .interest (due+4)]) {} ⟨day,24⟩ ⟨due+7,24⟩
private def beforeVote := datedSelection (due+3) matches .ok (.ok (.choose _ _))
private def afterVote := match datedSelection (due+4) with
  | .ok (.ok (.settled b)) => totals b == totals interestBranch
  | _ => false
#guard beforeVote && afterVote && confirmedLater

private def principalAfter (day : Nat) :=
  (replay sale ⟨sale.balances,0,fun _ => []⟩ (visible ⟨day,24⟩ payments)).map fun book =>
    (book.remaining.first,book.remaining.second,book.unapplied)

example : principalAfter (due+3) = .ok (18300000,100,0) ∧
    principalAfter (due+4) = .ok (0,100,0) := ⟨rfl,rfl⟩

private def afternoon : List Event := [⟨⟨due+3,12⟩,100,.atPayment .first⟩,
  ⟨⟨due+3,13⟩,200,.atPayment .first⟩,⟨⟨due+3,13⟩,300,.atPayment .first⟩,⟨⟨due+3,14⟩,400,.atPayment .first⟩]

example :
    let extra := betweenCuts ⟨due+3,12⟩ ⟨due+3,13⟩ afternoon
    extra.map Event.amount = [200,300] ∧
      ((replay sale ⟨sale.balances,0,fun _ => []⟩ (visible ⟨due+3,12⟩ afternoon)).bind
        (fun first => (replay sale first extra).map (fun last => last.remaining.first))) = .ok 36599400 :=
  ⟨rfl,rfl⟩

example :
    let paired : List Event := [⟨⟨due+3,13⟩,50,.atPayment .first⟩,⟨⟨due+3,13⟩,150,.atPayment .second⟩]
    (replay sale ⟨sale.balances,0,fun _ => []⟩ paired).map (fun b =>
      ((b.rows .first).map Delay.Entry.amount,(b.rows .second).map Delay.Entry.amount,
       b.remaining.first,b.remaining.second,b.unapplied)) = .ok ([0,50],[100,0],36599950,0,50) := rfl

private def designated : Event := ⟨⟨due+3,13⟩,50,.atPayment .first⟩
private def diverted : CreditLine := ⟨designated,⟨0,50⟩⟩
private def divertedBook : Book := ⟨⟨36600000,50⟩,0,fun side => [diverted.entry side]⟩

example : CreditsExplain ⟨sale.balances,0,fun _ => []⟩ divertedBook [designated] [diverted] ∧
    checkCredits sale ⟨sale.balances,0,fun _ => []⟩ [diverted] =
      .error (.wrongShares diverted ⟨50,0⟩) := by
  constructor
  · refine ⟨rfl,?_,rfl,?_⟩
    · intro line mem
      have eq : line = diverted := by simpa using mem
      rw [eq]; decide
    · intro side; cases side <;> exact ⟨rfl,rfl⟩
  · rfl

private def equalDates := {sale with second := sale.first,balances := ⟨2,1⟩}
private def firstUnit : CreditLine := ⟨{designated with amount := 1},⟨1,0⟩⟩
private def undirected : Event := {designated with amount := 1,direction := .absent}

example : checkCredits equalDates ⟨equalDates.balances,0,fun _ => []⟩
    [firstUnit,⟨undirected,⟨0,1⟩⟩,diverted] = .error (.unresolved undirected .fractionalUnit) := rfl

end Examples
end Obligations.Audit.CalendarSanctionChoice
