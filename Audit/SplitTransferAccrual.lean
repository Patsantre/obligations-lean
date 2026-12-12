import Audit.SplitTransferBook
import Obligations.DefaultInterest

namespace Obligations.Audit.SplitTransferAccrual
open PaymentAllocation PaymentComponents DesignatedPayment SplitTransferParagraphs
open Damages.DefaultInterest
open RecipientPayment (AmountOnDay)

variable {K P I : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq P]

/-- День открытия графика и причитающиеся части цены по каждому договору.
По умолчанию вся цена подлежит уплате в день открытия. -/
structure Terms (K : Type) where
  dueDay : Side → Nat
  episode : Side → K
  currency : K
  district : K
  rates : Rates K
  liable : Side → Nat → Penalty.Liability
  rounding : CurrencyClause.Rounding := .exact

  installments : Side → Nat → List AmountOnDay := fun i face => [⟨dueDay i,face⟩]
  covers : ∀ i face, ((installments i face).map AmountOnDay.amount).foldl (· + ·) 0 = face := by
    intros; simp

structure State (s : Sales K P I) where
  accounts : Accounts s
  face : Side → Nat
  principalPayments : Side → List AmountOnDay
  assessed : Side → Nat
  last : Surety.Moment

def opening (a : Accounts s) (since : Surety.Moment) : State s :=
  ⟨a,fun i => (a.debt i).principal,fun _ => [],fun _ => 0,since⟩

def schedule (st : State s) (terms : Terms K) (i : Side) : Security.Installments K P :=
  ⟨(s.contract i).id,s.buyer,s.seller,terms.dueDay i,st.face i,terms.installments i (st.face i),
    terms.covers i _,st.principalPayments i⟩

def episodeCharges (st : State s) (terms : Terms K) (i : Side) (cut : Surety.Moment) :=
  let debt := schedule st terms i
  (installmentStarts debt cut.day).map fun start =>
    let a := ofInstallments (s.contract i).id (terms.episode i) terms.currency terms.district
      debt start cut terms.rates (terms.liable i)
    (start,({a with rounding := terms.rounding}).accrued cut cut)

/-- Каждый эпизод закрывается по выбранному правилу округления. Общая сумма
включает все успешно рассчитанные эпизоды на дату квитанции. -/
def charge (st : State s) (terms : Terms K) (i : Side) (cut : Surety.Moment) :
    Except (Damages.DefaultInterest.Issue K) Accrued := do
  let mut total : Accrued := {}
  for (_,entry) in episodeCharges st terms i cut do
    let x ← entry
    total := ⟨total.firstCharged.orElse (fun _ => x.firstCharged),
      x.lastCharged.orElse (fun _ => total.lastCharged),
      InterestForUse.add total.exact x.exact,total.amount + x.amount⟩
  return total

/-- Каждый день с положительной просроченной суммой входит ровно в один
из рассчитанных эпизодов, и его начало встречается в ведомости один раз. -/
theorem episode_coverage (st : State s) (terms : Terms K) (i : Side) (cut : Surety.Moment)
    (day : Nat) (afterOpen : terms.dueDay i < day) (within : day ≤ cut.day) :
    let debt := schedule st terms i
    let base := fun d => ((Penalty.installmentDelay debt (fun _ => .liable)).breachOn d).getD 0
    let starts := (episodeCharges st terms i cut).map Prod.fst
    0 < base day ↔ ∃ start, (starts.filter (fun d => decide (d = start))).length = 1 ∧
      inEpisode base start day ∧ ∀ other, other ∈ starts → inEpisode base other day → other = start := by
  intro debt base starts
  have listEq : starts = episodeStarts base (terms.dueDay i) cut.day := by
    simp [starts,episodeCharges,installmentStarts,base,debt,schedule,List.map_map,Function.comp_def]
  have zero : base (terms.dueDay i) = 0 := by
    generalize h : terms.dueDay i = openingDay
    cases openingDay with
    | zero => rfl
    | succ d =>
      let due := (debt.position d).due
      change (if due = 0 then (none : Option Nat) else some due).getD 0 = 0
      have early : d < terms.dueDay i := by omega
      simp [due,debt,schedule,Security.Installments.position,Security.Installments.positionAfterReturns,early]
  rw [listEq,episode_partition base _ _ day zero afterOpen within]
  constructor
  · rintro ⟨start,mem,span,unique⟩
    exact ⟨start,by rw [episode_start_multiplicity,if_pos mem],span,unique⟩
  · rintro ⟨start,count,span,unique⟩
    rw [episode_start_multiplicity] at count
    split at count <;> first | contradiction | exact ⟨start,by assumption,span,unique⟩

inductive Issue (K : Type) where
  | chronology
  | interest (side : Side) (reason : Damages.DefaultInterest.Issue K)
  | revisedDown (side : Side)
  | payment (reason : Unresolved)

def amount (st : State s) (terms : Terms K) (i : Side) (cut : Surety.Moment) :
    Except (Issue K) Nat := do
  let value ← (charge st terms i cut).mapError (.interest i)
  if value.amount < st.assessed i then throw (.revisedDown i)
  return value.amount

def loadCharges (a : Accounts s) (delta : Side → Nat) : Accounts s :=
  {a with first := {a.first with delayInterest := a.first.delayInterest + delta .first},
          second := {a.second with delayInterest := a.second.delayInterest + delta .second}}

def advance (st : State s) (t : SplitTransferBook.Transfer) (now : Side → Nat) (after : Accounts s) : State s :=
  ⟨after,st.face,fun i => st.principalPayments i ++
    [⟨t.received.day,(st.accounts.debt i).principal - (after.debt i).principal⟩],now,t.received⟩

def post (st : State s) (terms : Terms K) (t : SplitTransferBook.Transfer) :
    Except (Issue K) (Outcome × State s) := do
  if t.received.before st.last then throw .chronology
  let x ← amount st terms .first t.received
  let y ← amount st terms .second t.received
  let now := fun i => portion ⟨x,y⟩ i
  let a := loadCharges st.accounts (fun i => now i - st.assessed i)
  let (o,b) ← (SplitTransferBook.step a t).mapError .payment
  return (o,advance st t now b)

private theorem posted (st : State s) (terms : Terms K) (t : SplitTransferBook.Transfer)
    (o : Outcome) (next : State s) (ok : post st terms t = .ok (o,next)) :
    st.last.day ≤ t.received.day ∧ ∃ now : Side → Nat,
      (∀ i, amount st terms i t.received = .ok (now i)) ∧
      SplitTransferBook.step (loadCharges st.accounts (fun i => now i - st.assessed i)) t =
        .ok (o,next.accounts) ∧ next = advance st t now next.accounts := by
  unfold post at ok
  cases date : t.received.before st.last <;> simp [date,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at ok
  cases left : amount st terms .first t.received <;> simp [left] at ok
  cases right : amount st terms .second t.received <;> simp [right] at ok
  rename_i x y
  let now := fun i => portion ⟨x,y⟩ i
  let a := loadCharges st.accounts (fun i => now i - st.assessed i)
  cases run : SplitTransferBook.step a t with
  | error err => simp [a,now] at run; simp [run,Except.mapError] at ok
  | ok pair =>
    obtain ⟨v,b⟩ := pair
    have posted := run
    dsimp only [a,now] at posted
    simp [posted,Except.mapError] at ok
    obtain ⟨rfl,rfl⟩ := ok
    refine ⟨?_,now,fun i => ?_,run,rfl⟩
    · simp [Surety.Moment.before] at date
      omega
    · cases i <;> assumption

theorem one_balance (st : State s) (terms : Terms K) (t : SplitTransferBook.Transfer)
    (o : Outcome) (next : State s) (ok : post st terms t = .ok (o,next)) (i : Side) :
    (next.accounts.debt i).total + portion o.shares i + st.assessed i =
      (st.accounts.debt i).total + next.assessed i ∧
    ∃ accrual, charge st terms i t.received = .ok accrual ∧ next.assessed i = accrual.amount := by
  obtain ⟨_,now,readings,run,nextEq⟩ := posted st terms t o next ok
  let a := loadCharges st.accounts (fun i => now i - st.assessed i)
  have read := readings i
  have amountEq : next.assessed i = now i := congrArg (fun z => z.assessed i) nextEq
  unfold amount at read
  cases rated : charge st terms i t.received <;>
    simp [rated,Except.mapError,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at read
  rename_i value
  split at read <;> try contradiction
  have valid : valid (SplitTransferBook.atReceipt a t) := by constructor <;> simp [SplitTransferBook.atReceipt,Surety.Moment.before]
  have w := ((SplitTransferBook.step_exact _ _ _ _ valid).mp run).1
  obtain ⟨_,_,shared⟩ := w.1
  have debts := (SplitTransferBook.step_agrees _ _ _ _ run).1
  have cash : o.accounts (.debt i) + portion o.shares i = (a.debt i).total := by
    cases i <;> first | exact shared.1.2.2.1 .first | exact shared.1.2.2.1 .second
  have total := (w.2.2.1 i).2
  have inc : (a.debt i).total = (st.accounts.debt i).total + (now i - st.assessed i) := by
    cases i <;> simp [a,loadCharges,Accounts.debt,Debt.total,Nat.add_assoc]
  have eq := Except.ok.inj read
  refine ⟨?_,value,rfl,amountEq.trans eq.symm⟩
  rw [amountEq]
  rw [debts,total]
  omega


def replay (st : State s) (terms : Terms K) :
    List SplitTransferBook.Transfer → Except (Issue K) (List Outcome × State s)
  | [] => .ok ([],st)
  | t :: ts => do
    let (o,b) ← post st terms t
    let (os,c) ← replay b terms ts
    return (o :: os,c)

theorem history_balance (st : State s) (terms : Terms K) (ts) (os) (c : State s)
    (ok : replay st terms ts = .ok (os,c)) (i : Side) :
    (c.accounts.debt i).total + SplitTransferBook.credited i os + st.assessed i =
      (st.accounts.debt i).total + c.assessed i := by
  induction ts generalizing st os with
  | nil => cases ok; rfl
  | cons t ts ih =>
    cases h : post st terms t <;> simp [replay,h,bind,Except.bind] at ok
    rename_i pair
    obtain ⟨o,b⟩ := pair
    cases rest : replay b terms ts <;> simp [rest,pure,Except.pure] at ok
    rename_i last
    obtain ⟨ys,z⟩ := last
    obtain ⟨rfl,rfl⟩ := ok
    have tail := ih _ _ rest
    have one := (one_balance _ _ _ _ _ h i).1
    simp only [SplitTransferBook.credited,List.map_cons,List.foldr_cons] at *
    omega

private def capital (st : State s) (i : Side) (day : Nat) :=
  st.face i - Security.totalBy (st.principalPayments i) day

private def Balanced (st : State s) :=
  ∀ i day, st.last.day ≤ day →
    (st.accounts.debt i).principal + Security.totalBy (st.principalPayments i) day = st.face i

private theorem principal_update (st : State s) (terms : Terms K) (t : SplitTransferBook.Transfer)
    (o : Outcome) (b : State s) (ok : post st terms t = .ok (o,b)) :
    st.last.day ≤ t.received.day ∧ b.last = t.received ∧
    (Balanced st → Balanced b) ∧ ∀ i day, day < t.received.day → capital b i day = capital st i day := by
  obtain ⟨le,now,_,run,eq⟩ := posted _ _ _ _ _ ok
  let a := loadCharges st.accounts (fun i => now i - st.assessed i)
  have valid : SplitTransferParagraphs.valid (SplitTransferBook.atReceipt a t) := by
    constructor <;> simp [SplitTransferBook.atReceipt,Surety.Moment.before]
  have pay := ((SplitTransferBook.step_exact _ _ _ _ valid).mp run).2
  obtain ⟨after,read,debts,_⟩ := SplitTransferBook.post_result a t.received.day o.shares
  have same := Except.ok.inj (read.symm.trans pay)
  have bound (i) : (b.accounts.debt i).principal ≤ (st.accounts.debt i).principal := by
    rw [← same,debts i]
    have principal : (a.debt i).principal = (st.accounts.debt i).principal := by cases i <;> rfl
    rw [← principal]
    exact remainingPrincipalBound ..
  have face := congrArg State.face eq
  have rows := congrArg State.principalPayments eq
  have stamp := congrArg State.last eq
  change b.face = st.face at face
  change b.last = t.received at stamp
  refine ⟨le,stamp,?_,?_⟩
  · intro initial i day latest
    rw [stamp] at latest
    have old := initial i day (Nat.le_trans le latest)
    have cap := bound i
    rw [face,rows]
    simp [advance,Security.totalBy,List.foldl_append,latest] at old ⊢
    omega
  · intro i day early
    simp [capital,face,rows,advance,Security.totalBy,List.foldl_append,Nat.not_le_of_lt early]

/-- Книга на конец дня. Хронология полной истории проверяется обычным replay. -/
def closeOfDay (st : State s) (terms : Terms K) (day : Nat) :
    List SplitTransferBook.Transfer → Except (Issue K) (State s)
  | [] => .ok st
  | t :: ts => do
    if day < t.received.day then return st
    let (_,b) ← post st terms t
    closeOfDay b terms day ts

private theorem before_suffix (st : State s) (terms : Terms K) (ts os) (c : State s)
    (ok : replay st terms ts = .ok (os,c)) (day : Nat) (early : day < st.last.day) (i : Side) :
    capital c i day = capital st i day := by
  induction ts generalizing st os with
  | nil => cases ok; rfl
  | cons t ts ih =>
    cases h : post st terms t <;> simp [replay,h,bind,Except.bind] at ok
    rename_i pair
    obtain ⟨o,b⟩ := pair
    cases rest : replay b terms ts <;> simp [rest,pure,Except.pure] at ok
    rename_i last
    obtain ⟨ys,z⟩ := last
    obtain ⟨rfl,rfl⟩ := ok
    obtain ⟨le,stamp,_,freeze⟩ := principal_update _ _ _ _ _ h
    have before : day < t.received.day := by omega
    exact (ih _ _ rest (stamp.symm ▸ before)).trans (freeze i day before)

private theorem close_capital (st : State s) (terms : Terms K) (ts os) (c : State s)
    (ok : replay st terms ts = .ok (os,c)) (day : Nat) (start : st.last.day ≤ day) (balanced : Balanced st) :
    ∃ b, closeOfDay st terms day ts = .ok b ∧ ∀ i, capital c i day = (b.accounts.debt i).principal := by
  have current (i) := balanced i day start
  induction ts generalizing st os with
  | nil =>
    cases ok
    exact ⟨_,rfl,fun i => by have := current i; unfold capital; omega⟩
  | cons t ts ih =>
    cases h : post st terms t <;> simp [replay,h,bind,Except.bind] at ok
    rename_i pair
    obtain ⟨o,b⟩ := pair
    cases rest : replay b terms ts <;> simp [rest,pure,Except.pure] at ok
    rename_i last
    obtain ⟨ys,z⟩ := last
    obtain ⟨rfl,rfl⟩ := ok
    obtain ⟨_,stamp,keep,freeze⟩ := principal_update _ _ _ _ _ h
    by_cases early : day < t.received.day
    · refine ⟨st,by simp [closeOfDay,early,pure,Except.pure],fun i => ?_⟩
      rw [before_suffix _ _ _ _ _ rest day (stamp.symm ▸ early) i,freeze i day early]
      have := current i
      unfold capital
      omega
    · have le : b.last.day ≤ day := by rw [stamp]; omega
      obtain ⟨z,read,cap⟩ := ih _ _ rest le (keep balanced) (fun i => keep balanced i day le)
      exact ⟨z,by simpa [closeOfDay,early,h,bind,Except.bind] using read,cap⟩

theorem daily_base (a : Accounts s) (since : Surety.Moment) (terms : Terms K) (ts os) (c : State s)
    (ok : replay (opening a since) terms ts = .ok (os,c)) (day : Nat) (started : since.day ≤ day) :
    ∃ b, closeOfDay (opening a since) terms day ts = .ok b ∧ ∀ i,
      let incident := Penalty.installmentDelay (schedule c terms i) (terms.liable i)
      (incident.breachOn (day+1)).getD 0 =
        if terms.dueDay i ≤ day then min (b.accounts.debt i).principal
          (Security.totalBy (terms.installments i (c.face i)) day - (c.face i - (b.accounts.debt i).principal))
        else 0 := by
  obtain ⟨b,read,cap⟩ := close_capital _ _ _ _ _ ok day started
    (by intro i d _; simp [opening,Security.totalBy])
  refine ⟨b,read,fun i => ?_⟩
  let due := ((schedule c terms i).position day).due
  change (if due = 0 then (none : Option Nat) else some due).getD 0 = _
  have amount := cap i
  unfold capital at amount
  have get : (if due = 0 then (none : Option Nat) else some due).getD 0 = due := by
    split <;> simp_all
  rw [get]
  by_cases mature : terms.dueDay i ≤ day
  · simp only [if_pos mature]
    simp only [due,schedule,Security.Installments.position,Security.Installments.positionAfterReturns,
      Nat.not_lt.mpr mature,if_false,Nat.sub_zero]
    omega
  · simp [due,schedule,Security.Installments.position,Security.Installments.positionAfterReturns,
      mature,Nat.lt_of_not_ge mature]

private def contracts : Sales Nat Nat Unit :=
  ⟨1,2,⟨1,(),1,5,.unsecured⟩,⟨2,(),1,5,.unsecured⟩,by decide⟩
private def start : State contracts :=
  opening ⟨contracts.opening,{},{}⟩ ⟨5,0⟩
/-- Условные ставка и делитель дают 10 процентов за день для проверки арифметики. -/
private def sample : Terms Nat :=
  {dueDay := fun _ => 5,episode := fun _ => 8,currency := 1,district := 2,
   rates :=
    {depositsFrom := 1,keyFrom := 2,ruble := 1,year := fun _ => .common,
     deposits := fun _ _ _ => none,keyRate := fun _ => some 1000,divisor := fun _ => some 1},
   liable := fun _ _ => .liable}
private def receipt (day cash : Nat) : SplitTransferBook.Transfer :=
  ⟨⟨day,0⟩,⟨cash,3⟩,⟨.dated 5 5,.unsecured,.unsecured,fun _ => false,.atPayment .first⟩⟩

private def totals (rows : List SplitTransferBook.Transfer) :=
  (replay start sample rows).toOption.map fun (_,b) =>
    (b.assessed .first,b.accounts.debt .first,b.assessed .second)

#guard totals [receipt 6 50] == some (10,⟨0,0,50,10⟩,10)
#guard totals [receipt 6 50,receipt 6 10] == some (10,⟨0,0,40,10⟩,10)
#guard totals [receipt 6 50,receipt 7 65] == some (15,⟨0,0,0,0⟩,20)

private def auditDay (day : Nat) :=
  let rows := [receipt 6 50,receipt 6 10,receipt 8 52]
  do
    let (_,final) ← replay start sample rows
    let earlier ← closeOfDay start sample day rows
    let incident := Penalty.installmentDelay (schedule final sample .first) (sample.liable .first)
    pure ((earlier.accounts.debt .first).principal,(incident.breachOn (day+1)).getD 0)

#guard (auditDay 5).toOption == some (100,100)
#guard (auditDay 6).toOption == some (40,40)
#guard (auditDay 7).toOption == some (40,40)
#guard (auditDay 8).toOption == some (0,0)

private def twoTerms : Terms Nat :=
  {sample with
    installments := fun _ face => [⟨5,min 50 face⟩,⟨8,face - min 50 face⟩],
    covers := by intro i face; simp; omega}

private def afterBreak := do
  let (_,b) ← replay start twoTerms [receipt 6 50,receipt 9 60]
  return ((episodeCharges b twoTerms .first ⟨9,0⟩).map Prod.fst,
    b.assessed .first,b.accounts.debt .first,b.assessed .second)

#guard afterBreak.toOption == some ([6,9],10,⟨0,0,0,0⟩,25)

end Obligations.Audit.SplitTransferAccrual
