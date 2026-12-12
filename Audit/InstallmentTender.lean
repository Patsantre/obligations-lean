import Audit.SplitTransferAccrual
import Audit.EarlyPerformanceConsistency

namespace Obligations.Audit.InstallmentTender
open PaymentAllocation DesignatedPayment SplitTransferAccrual TimingOfSale
open SplitTransferParagraphs (Outcome)

variable {K P I : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq P]

/-- Согласие на конкретное досрочное зачисление выражено предельной суммой.
Сфера проверки — только уменьшение цены; прочие условия предложения установлены. -/
structure Evidence where
  arose : Side → Nat
  policy : Side → EarlyPolicy
  acceptedEarly : Side → Nat

def applied (st next : State s) (i : Side) :=
  (st.accounts.debt i).principal - (next.accounts.debt i).principal

def dueNow (st : State s) (terms : Terms K) (day : Nat) (i : Side) :=
  ((schedule st terms i).position day).due

def needsConsent (st next : State s) (terms : Terms K) (day : Nat) (e : Evidence) (i : Side) :=
  if (e.policy i).permits then 0 else applied st next i - dueNow st terms day i

def supported (st next : State s) (terms : Terms K) (day : Nat) (e : Evidence) (i : Side) : Prop :=
  (0 < applied st next i → e.arose i ≤ day) ∧ needsConsent st next terms day e i ≤ e.acceptedEarly i

instance (st next : State s) (terms : Terms K) (day : Nat) (e : Evidence) (i : Side) :
    Decidable (supported st next terms day e i) := by unfold supported; infer_instance

/-- Независимое разложение уменьшения цены на созревшую и досрочную части.
Сумма, требующая согласия, проверяется только при отсутствии права исполнить раньше. -/
theorem supported_iff (st next : State s) (terms : Terms K) (day : Nat) (e : Evidence) (i : Side) :
    supported st next terms day e i ↔
      (0 < applied st next i → e.arose i ≤ day) ∧
      ∃ mature early, mature ≤ dueNow st terms day i ∧ mature + early = applied st next i ∧
        ((e.policy i).permits = false → early ≤ e.acceptedEarly i) := by
  unfold supported needsConsent
  cases (e.policy i).permits <;> simp only [Bool.false_eq_true,if_false,if_true] <;> constructor
  all_goals first
    | rintro ⟨formed,bound⟩
      refine ⟨formed,min (applied st next i) (dueNow st terms day i),
        applied st next i - dueNow st terms day i,Nat.min_le_right ..,by omega,?_⟩
      simp_all
    | rintro ⟨formed,m,n,cap,sum,allowed⟩
      exact ⟨formed,by simp_all <;> omega⟩

/-- Для одной будущей части графика та же политика определяет оценку срока
зарегистрированной моделью § 9. Условия возникновения и даты заданы явно. -/
theorem installment_timing (h : EarlyPerformanceConsistency.History)
    (formed : h.arose ≤ h.offered) (future : h.offered < h.period.first) :
    (classify h.period h.policy h.offered ≠ .earlyWithoutRight) ↔ h.policy.permits = true := by
  rw [← EarlyPerformanceConsistency.earliest_iff h formed]
  cases p : h.policy.permits <;> simp [firstPayable,p,formed,Nat.not_le_of_lt future]

theorem future_finding (a : Consistency.Assessment EarlyPerformanceConsistency.History Unit)
    (allowed : EarlyPerformanceConsistency.early.admissible a)
    (future : a.history.offered < a.history.period.first) :
    ∃ o, Consistency.Composition.Witness EarlyPerformanceConsistency.early a o ∧
      (o.timing ≠ .earlyWithoutRight ↔ a.history.policy.permits = true) := by
  have source : Paragraphs.Specializes EarlyPerformanceConsistency.early
      (Paragraphs.entry ⟨.performance,8⟩).statement := .direct
  obtain ⟨o,w⟩ := source.realizable (Paragraphs.entry ⟨.performance,8⟩).proved a allowed
  have timing := w.2 () .timing (.timing (classify a.history.period a.history.policy a.history.offered)) rfl
  change classify _ _ _ = o.timing at timing
  exact ⟨o,w,timing ▸ installment_timing _ allowed.2.1 future⟩

inductive Issue (K : Type) where
  | posting (reason : SplitTransferAccrual.Issue K)
  | timing (side : Side)

def check (st : State s) (terms : Terms K) (t : SplitTransferBook.Transfer) (e : Evidence) :
    Except (Issue K) (Outcome × State s) := do
  let (o,next) ← (post st terms t).mapError .posting
  if ¬ supported st next terms t.received.day e .first then throw (.timing .first)
  if ¬ supported st next terms t.received.day e .second then throw (.timing .second)
  return (o,next)

theorem check_exact (st : State s) (terms : Terms K) (t : SplitTransferBook.Transfer) (e : Evidence)
    (o : Outcome) (next : State s) :
    check st terms t e = .ok (o,next) ↔ post st terms t = .ok (o,next) ∧
      ∀ i, supported st next terms t.received.day e i := by
  cases run : post st terms t with
  | error err => simp [check,run,Except.mapError,bind,Except.bind]
  | ok pair =>
    obtain ⟨v,b⟩ := pair
    by_cases first : supported st b terms t.received.day e .first <;>
      by_cases second : supported st b terms t.received.day e .second <;>
      simp [check,run,Except.mapError,bind,Except.bind,throw,MonadExceptOf.throw,pure,Except.pure,first,second]
    all_goals first
      | rintro rfl rfl i; cases i <;> assumption
      | rintro rfl rfl; exact ⟨.first,first⟩
      | rintro rfl rfl; exact ⟨.second,second⟩

abbrev Offer := SplitTransferBook.Transfer × Evidence

def replay (st : State s) (terms : Terms K) :
    List Offer → Except (Issue K) (List Outcome × State s)
  | [] => .ok ([],st)
  | (t,e) :: ts => do
    let (o,b) ← check st terms t e
    let (os,c) ← replay b terms ts
    return (o :: os,c)

theorem agrees_with_accrual (st : State s) (terms : Terms K) (ts : List Offer) (os) (c : State s)
    (ok : replay st terms ts = .ok (os,c)) :
    SplitTransferAccrual.replay st terms (ts.map Prod.fst) = .ok (os,c) := by
  induction ts generalizing st os with
  | nil => cases ok; rfl
  | cons pair ts ih =>
    obtain ⟨t,e⟩ := pair
    cases checked : check st terms t e <;> simp [replay,checked,bind,Except.bind] at ok
    rename_i row
    obtain ⟨o,b⟩ := row
    cases rest : replay b terms ts <;> simp [rest,pure,Except.pure] at ok
    rename_i last
    obtain ⟨ys,z⟩ := last
    obtain ⟨rfl,rfl⟩ := ok
    have posted := ((check_exact ..).mp checked).1
    simp [SplitTransferAccrual.replay,posted,ih b ys rest,bind,Except.bind,pure,Except.pure]

private def sales : Sales Nat Nat Unit := ⟨1,2,⟨1,(),1,5,.unsecured⟩,⟨2,(),1,5,.unsecured⟩,by decide⟩
private def start : State sales := opening ⟨sales.opening,{costs := 10},{}⟩ ⟨5,0⟩
private def terms : Terms Nat where
  dueDay _ := 5
  episode _ := 1
  currency := 1
  district := 2
  rates := {depositsFrom := 1,keyFrom := 2,ruble := 1,year := fun _ => .common,
            deposits := fun _ _ _ => none,keyRate := fun _ => some 0}
  liable _ _ := .liable
  installments _ face := [⟨5,min face 50⟩,⟨8,face - min face 50⟩]
  covers := by intro i face; simp; omega

private def receipt (day cash : Nat) : SplitTransferBook.Transfer :=
  ⟨⟨day,0⟩,⟨cash,3⟩,⟨.dated 5 5,.unsecured,.unsecured,fun _ => false,.atPayment .first⟩⟩

private def evidence (policy : EarlyPolicy) (limit : Nat) : Evidence :=
  ⟨fun _ => 5,fun _ => policy,fun _ => limit⟩

private def result (p : EarlyPolicy) (limit : Nat) (day : Nat) :=
  match replay start terms [(receipt 5 30,evidence p 0),(receipt day 60,evidence p limit)] with
  | .ok (_,b) => some (b.accounts.debt .first).principal
  | .error _ => none

#guard result (.betweenBusinesses none) 29 6 == none
#guard result (.betweenBusinesses none) 30 6 == some 20
#guard result (.ordinary none) 0 6 == some 20
#guard result (.betweenBusinesses none) 0 8 == some 20

end Obligations.Audit.InstallmentTender
