import Audit.AwardCredits

namespace Obligations.Audit.AwardArchive
open Consistency Composition Damages CourtOffsetConsistency CourtAwardEvidence
open Repeated Repeated.AwardsLedger AwardCredits
open Surety (Moment)

variable {K P I : Type} [DecidableEq K] [DecidableEq P]

structure Request where
  cut : Moment
  known : Moment
  observed : Observation

def atDate (f : File K P) (r : Request) :=
  {f with penalty := f.penalty.filter (fun doc => !r.known.before doc.known)}

theorem document (f : File K P) (r : Request) (doc : PenaltyAward K P) :
    (atDate f r).penalty = some doc ↔ f.penalty = some doc ∧ r.known.before doc.known = false := by
  cases e : f.penalty with
  | none => simp [atDate,e,Option.filter]
  | some d => cases h : r.known.before d.known <;> simp [atDate,e,h,Option.filter] <;> rintro rfl <;> exact h

variable (h : Hearing K P) (terms : TariffFile K P) (f : File K P) (r : Request)

def load : Except (Issue K) (Snapshot K P × List (Receipt K P)) := do
  let file := atDate f r
  let rows ← file.entries r.cut r.known
  let restored := rows.filter (fun row => row.credit matches .restored _)
  let loss ← file.assessLoss restored r.cut r.known
  let ledger : OffsetDamagesConsistency.History K P :=
    ⟨file,0,loss,restored,rows.filter (·.credit == .paidPenalty),rows.filter (·.credit == .paidDamages)⟩
  let hearing := {h with assessment := {h.assessment with cut := r.cut, knownThrough := r.known}}
  let span ← checkedRange hearing terms ledger
  return (⟨r.cut,r.known,ledger,r.observed,span⟩,rows)

variable (s : Snapshot K P) (rows : List (Receipt K P))

structure Linked : Prop where
  cut : s.cut = r.cut
  known : s.known = r.known
  history : s.ledger.file = atDate f r
  observed : s.observed = r.observed
  complete : f.completeThrough.before r.cut = false
  read : f.entries r.cut r.known = .ok rows
  ready : Ready h terms s
  penalties : s.ledger.penalties = rows.filter (·.credit == .paidPenalty)
  damages : s.ledger.damages = rows.filter (·.credit == .paidDamages)
  restored : s.ledger.restored = rows.filter (fun row => row.credit matches .restored _)

theorem loaded (ok : load h terms f r = .ok (s,rows)) : Linked h terms f r s rows := by
  simp only [load,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  rename_i xs read
  split at ok
  · contradiction
  rename_i loss assessed
  split at ok
  · contradiction
  rename_i range checked
  cases ok
  obtain ⟨avail,⟨inc,valid⟩,complete,records⟩ := (checkedRange_exact ..).mp checked
  exact ⟨rfl,rfl,rfl,rfl,complete,read,⟨inc,valid,records,avail⟩,rfl,rfl,rfl⟩

theorem earlier (t : Request) (u : Snapshot K P) (ys : List (Receipt K P))
    (x : Linked h terms f r s rows) (y : Linked h terms f t u ys)
    (order : t.cut.before r.cut = false) :
    rows = ys.filter (fun e => !r.cut.before e.when) :=
  ReceiptHistory.earlier_entries _ _ _ _ _ order x.read y.read

def initial (s : Snapshot K P) (n : Nat) : PaymentAllocation.Amounts :=
  ⟨n,s.ledger.loss.net-n⟩

def Posts (o : Outcome) : Prop :=
  match o with
  | .openMinimum => PenaltyConsistency.court.gap (view h s).assessment ()
  | .settled n p d =>
    ∃ extra, Trace s.cut s.known (initial s n) rows ⟨⟨p,d⟩,extra⟩ ∧
      p+d+sumCredits rows .paidPenalty+sumCredits rows .paidDamages =
        max n s.ledger.loss.net + extra ∧
      extra = sumCredits rows .paidPenalty + sumCredits rows .paidDamages - max n s.ledger.loss.net

theorem posts (ok : Linked h terms f r s rows) (x : Option Nat)
    (w : Explains h terms s x (reading s.ledger x)) :
    Posts h s rows (reading s.ledger x) := by
  cases x with
  | none => exact w.2.1.2
  | some n =>
    have p : sumCredits s.ledger.penalties .paidPenalty = sumCredits rows .paidPenalty := by
      rw [ok.penalties]
      exact PerformanceInKind.CourtPayment.sumCredits_filter _ _ _ (by intro r _ eq; simp [eq])
    have d : sumCredits s.ledger.damages .paidDamages = sumCredits rows .paidDamages := by
      rw [ok.damages]
      exact PerformanceInKind.CourtPayment.sumCredits_filter _ _ _ (by intro r _ eq; simp [eq])
    have total : (initial s n).total = max n s.ledger.loss.net := by
      simp only [initial,PaymentAllocation.Amounts.total]; omega
    have clock : s.known.before s.cut = false := ok.ready.2.1.1
    have trace := (trace_iff _ _ clock (initial s n) rows _).mpr rfl
    have sum := balance (initial s n) rows
    rw [run_exact] at trace sum
    rw [total] at sum
    simp only [reading,Posts,p,d]
    refine ⟨(summary (initial s n) (sumCredits rows .paidPenalty) (sumCredits rows .paidDamages)).extra,
      trace,sum,?_⟩
    simp only [summary,total]

open CourtAwardRange

private theorem read_value (g : Hearing K P) (file : File K P) (doc : PenaltyAward K P)
    (seen : file.penalty = some doc) (ok : g.readFiled file = .ok n) :
    n = doc.decision.awarded := by
  unfold Hearing.readFiled at ok
  split at ok
  · contradiction
  rw [seen] at ok
  dsimp only at ok
  iterate 2 (split at ok; next => contradiction)
  cases check : doc.checkPeriod g.assessment.cut g.assessment.knownThrough <;> rw [check] at ok
  case error => contradiction
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i eq
  simp at eq
  cases ok
  rw [eq]

def base (h : Hearing K P) :=
  awards h.assessment.history.accrued.amount h.assessment.history.floor h.assessment.reading

theorem range_of_file (history : s.ledger.file = atDate f r)
    (valid : PenaltyConsistency.court.admissible (view h s).assessment)
    (run : available (view h s) terms s.ledger.file = .ok s.range) (x : Option Nat) :
    s.range.admits x ↔ (base h).admits x ∧
      ∀ doc, f.penalty = some doc → r.known.before doc.known = false → x = some doc.decision.awarded := by
  let g := view h s
  have grounds := valid.2
  change g.assessment.history.findings.review g.assessment.history.accrued.origin = .mayReduce at grounds
  change available g terms s.ledger.file = .ok s.range at run
  have seen (doc) : s.ledger.file.penalty = some doc ↔
      f.penalty = some doc ∧ r.known.before doc.known = false := by rw [history,document]
  cases checked : g.checkTariff terms s.ledger.file with
  | error e => simp [available,checked,bind,Except.bind] at run
  | ok unit =>
    cases filed : s.ledger.file.penalty with
    | none =>
      simp [available,checked,grounds,filed,bind,Except.bind,pure,Except.pure] at run
      have eq : base h = s.range := run
      rw [eq]
      exact ⟨fun hx => ⟨hx,fun doc e d => by
        have impossible := (seen doc).mpr ⟨e,d⟩
        rw [filed] at impossible; contradiction⟩,And.left⟩
    | some doc =>
      cases read : g.readFiled s.ledger.file with
      | error e => simp [available,checked,grounds,filed,read,bind,Except.bind,pure,Except.pure] at run
      | ok n =>
        simp [available,checked,grounds,filed,read,bind,Except.bind,pure,Except.pure] at run
        have eq := read_value g _ doc filed read
        have permitted : (base h).admits (some n) :=
          (awards_exact g.assessment valid _).mpr (filed_witness g _ valid read)
        rw [← run]
        constructor
        · intro hx
          have result : x = some n := by
            cases x with
            | none => contradiction
            | some k => exact congrArg some (Nat.le_antisymm hx.2 hx.1)
          subst x
          refine ⟨permitted,fun other e d => ?_⟩
          have same := Option.some.inj (filed.symm.trans ((seen other).mpr ⟨e,d⟩))
          rw [← same,eq]
        · intro hx
          obtain ⟨e,d⟩ := (seen doc).mp filed
          rw [hx.2 doc e d,← eq]
          exact ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem range_exact (ok : Linked h terms f r s rows) (x : Option Nat) :
    s.range.admits x ↔ (base h).admits x ∧
      ∀ doc, f.penalty = some doc → r.known.before doc.known = false → x = some doc.decision.awarded := by
  exact range_of_file h terms f r s ok.history ok.ready.2.1 ok.ready.2.2.2 x

theorem available_nonempty (valid : PenaltyConsistency.court.admissible (view h s).assessment)
    (run : available (view h s) terms s.ledger.file = .ok s.range) : ∃ x, s.range.admits x := by
  let g := view h s
  change available g terms s.ledger.file = .ok s.range at run
  have grounds := valid.2
  change g.assessment.history.findings.review g.assessment.history.accrued.origin = .mayReduce at grounds
  cases checked : g.checkTariff terms s.ledger.file with
  | error e => simp [available,checked,bind,Except.bind] at run
  | ok unit =>
    cases filed : s.ledger.file.penalty with
    | none =>
      simp [available,checked,grounds,filed,bind,Except.bind,pure,Except.pure] at run
      obtain ⟨v,w⟩ := PenaltyConsistency.court_realizable g.assessment valid
      rw [← run]
      exact ⟨v,(awards_exact _ valid _).mpr w⟩
    | some doc =>
      cases read : g.readFiled s.ledger.file with
      | error e => simp [available,checked,grounds,filed,read,bind,Except.bind,pure,Except.pure] at run
      | ok n =>
        simp [available,checked,grounds,filed,read,bind,Except.bind,pure,Except.pure] at run
        rw [← run]
        exact ⟨some n,Nat.le_refl _,Nat.le_refl _⟩

theorem admits_one (ok : Linked h terms f r s rows) : ∃ x, s.range.admits x := by
  exact available_nonempty h terms s ok.ready.2.1 ok.ready.2.2.2

section Family
variable (requests : I → Request) (snaps : I → Snapshot K P) (journal : I → List (Receipt K P))


def Joint (x : Option Nat) :=
  ∀ i, let o := reading (snaps i).ledger x
       Explains h terms (snaps i) x o ∧ Posts h (snaps i) (journal i) o

theorem exact_at
    (accepted : ∀ i, load h terms f (requests i) = .ok (snaps i,journal i))
    (x : Option Nat) :
    Joint h terms snaps journal x ↔ ∀ i, allowed (snaps i) x := by
  constructor
  · intro j i
    have ok := loaded _ _ _ _ _ _ (accepted i)
    exact (AwardsLedger.exact _ _ _ ok.ready _).mpr ⟨_,(j i).1⟩
  intro allowedAt i
  have ok := loaded _ _ _ _ _ _ (accepted i)
  obtain ⟨o,w⟩ := (AwardsLedger.exact _ _ _ ok.ready _).mp (allowedAt i)
  rw [computed h _ _ _ w.2.1 w.2.2.1] at w
  exact ⟨w,posts _ _ _ _ _ _ ok x w⟩

theorem pairwise_iff
    (accepted : ∀ i, load h terms f (requests i) = .ok (snaps i,journal i))
    (i₀ : I) :
    (∃ x, Joint h terms snaps journal x) ↔ Pairwise (fun i => allowed (snaps i)) := by
  rw [← shared h terms snaps i₀ (fun i => (loaded _ _ _ _ _ _ (accepted i)).ready)]
  constructor
  · rintro ⟨x,j⟩
    exact ⟨x,fun i => (j i).1⟩
  · rintro ⟨x,w⟩
    exact ⟨x,fun i => ⟨w i,posts _ _ _ _ _ _ (loaded _ _ _ _ _ _ (accepted i)) x (w i)⟩⟩

/-- Отсутствие внешних ограничений на остатки. Судебное решение,
если оно доступно на срезе, остаётся обязательным для всего архива. -/
def unrestricted : Observation :=
  ⟨fun _ => True,fun _ => True,fun _ => True,True,by
    unfold NatInterval; exact ⟨by intros; trivial,by intros; trivial,by intros; trivial⟩⟩

theorem joint
    (accepted : ∀ i, load h terms f (requests i) = .ok (snaps i,journal i))
    (i₀ : I) (free : ∀ i, (requests i).observed = unrestricted) :
    ∃ x, Joint h terms snaps journal x := by
  have ok := fun i => loaded _ _ _ _ _ _ (accepted i)
  suffices common : ∃ x, (base h).admits x ∧ ∀ i doc,
      f.penalty = some doc → (requests i).known.before doc.known = false →
        x = some doc.decision.awarded by
    obtain ⟨x,allowedBase,doc⟩ := common
    refine ⟨x,(exact_at _ _ _ _ _ _ accepted x).mpr (fun i => ⟨?_,?_⟩)⟩
    · exact (range_exact _ _ _ _ _ _ (ok i) x).mpr ⟨allowedBase,doc i⟩
    · rw [(ok i).observed,free i]
      cases x
      · exact trivial
      · exact ⟨trivial,trivial,trivial⟩
  by_cases seen : ∃ i doc, f.penalty = some doc ∧ (requests i).known.before doc.known = false
  · obtain ⟨i,doc,eq,date⟩ := seen
    obtain ⟨x,hx⟩ := admits_one _ _ _ _ _ _ (ok i)
    obtain ⟨mem,same⟩ := (range_exact _ _ _ _ _ _ (ok i) x).mp hx
    refine ⟨x,mem,?_⟩
    intro j other e _
    rw [← Option.some.inj (eq.symm.trans e)]
    exact same _ eq date
  · obtain ⟨x,hx⟩ := admits_one _ _ _ _ _ _ (ok i₀)
    exact ⟨x,((range_exact _ _ _ _ _ _ (ok i₀) x).mp hx).1,
      fun i doc e d => False.elim (seen ⟨i,doc,e,d⟩)⟩

end Family

def later (t : Moment) (xs : List (Receipt K P)) := xs.filter (fun row => t.before row.when)

private theorem separate (t : Moment) (xs : List (Receipt K P)) (kind : Credit K) :
    sumCredits (later t xs ++ xs.filter (fun row => !t.before row.when)) kind = sumCredits xs kind := by
  have add (l u : List (Receipt K P)) :
      sumCredits (l ++ u) kind = sumCredits l kind + sumCredits u kind := by
    induction l with
    | nil => simp [sumCredits]
    | cons x l ih =>
      change sumCredits (x :: (l ++ u)) kind = _
      rw [DefaultInterestConsistency.credit_cons,DefaultInterestConsistency.credit_cons,ih,Nat.add_assoc]
  rw [add]
  unfold later
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    cases d : t.before r.when <;> simp only [List.filter,d,Bool.not_false,Bool.not_true,if_true,if_false,
      DefaultInterestConsistency.credit_cons] <;> omega

private theorem restart (b : PaymentAllocation.Amounts) (xs ys : List (Receipt K P)) :
    run b (xs ++ ys) = xs.foldr (fun r s => applyRow s r) (run b ys) := by
  induction xs with
  | nil => rfl
  | cons r rs ih => exact congrArg (fun s => applyRow s r) ih

/-- На фиксированной базе начисления можно продолжить прежнюю ведомость.
Достаточно совпадения части потерь сверх присуждения. -/
theorem resume (t : Request) (u : Snapshot K P) (ys : List (Receipt K P))
    (x : Linked h terms f r s rows) (y : Linked h terms f t u ys)
    (order : t.cut.before r.cut = false) (n : Nat)
    (same : s.ledger.loss.net - n = u.ledger.loss.net - n) :
    run (initial u n) ys =
      (later r.cut ys).foldr (fun row state => applyRow state row) (run (initial s n) rows) := by
  rw [show initial s n = initial u n by unfold initial; rw [same],← restart,
    earlier _ _ _ _ _ _ _ _ _ x y order]
  exact same_totals _ _ _ (separate ..).symm (separate ..).symm

end Obligations.Audit.AwardArchive

namespace Obligations.Audit.AwardArchive.Example
open CourtAwardHistory.Examples Damages Repeated.AwardsLedger AwardCredits

private def file := (afterDecision 16 16).ledger.file
private def request (late : Bool) : Request :=
  let t : Surety.Moment := if late then ⟨4,0⟩ else ⟨2,0⟩
  ⟨t,t,unrestricted⟩

private def read (f : File String String) (i : Bool) := load hearing terms f (request i)
private def data (i : Bool) := (read file i).toOption.get (by cases i <;> rfl)
private def snap (i : Bool) := (data i).1
private def ledger (i : Bool) := (data i).2
private theorem success (i : Bool) :
    load hearing terms file (request i) = .ok (snap i,ledger i) := by cases i <;> rfl

theorem actual : Joint hearing terms snap ledger (some 16) ∧
    run (initial (snap false) 16) (ledger false) = ⟨⟨16,4⟩,0⟩ ∧
    run (initial (snap true) 16) (ledger true) = ⟨⟨16,0⟩,0⟩ := by
  refine ⟨(exact_at _ _ _ _ _ _ success _).mpr ?_,rfl,rfl⟩
  intro i
  cases i <;> exact ⟨⟨by decide,by decide⟩,trivial,trivial,trivial⟩

theorem unique (x) (w : Joint hearing terms snap ledger x) : x = some 16 := by
  have a := ((exact_at _ _ _ _ _ _ success _).mp w true).1
  cases x with
  | none => exact False.elim a
  | some n => exact congrArg some (Nat.le_antisymm a.2 a.1)

private def paid : Receipt String String :=
  ⟨file.ref,"платёж","рубль",⟨3,0⟩,⟨3,0⟩,.paidDamages,4⟩
private def extra : Receipt String String :=
  ⟨file.ref,"остаток","рубль",⟨4,0⟩,⟨4,0⟩,.paidDamages,19⟩

private def finalState (rs : List (Receipt String String)) :=
  (read {file with receipts := rs} true).map fun x => run (initial x.1 16) x.2

example : finalState [paid,extra,paid] = .ok ⟨⟨0,0⟩,3⟩ := by rfl
example : finalState [extra,paid] = .ok ⟨⟨0,0⟩,3⟩ := by rfl
example : finalState [paid,{paid with credit := .paidPenalty}] =
    .error (.conflictingEntry "платёж") := by rfl
example : finalState [{paid with known := ⟨5,0⟩}] = .error (.factNeeded "платёж") := by rfl

end Obligations.Audit.AwardArchive.Example
