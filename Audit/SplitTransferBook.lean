import Audit.SplitTransferParagraphs

namespace Obligations.Audit.SplitTransferBook
open PaymentAllocation PaymentComponents DesignatedPayment Consistency SplitTransferParagraphs
open PaymentDirectionConsistency (Facts)

variable {Id Party Item : Type} {s : Sales Id Party Item} [DecidableEq Id]

structure Transfer where
  received : Surety.Moment
  money : PerformanceCosts.Transfer
  facts : Facts

def atReceipt (a : Accounts s) (t : Transfer) : Assessment History Unit :=
  ⟨⟨a.debt,fun i => (a.charges i).priority,t.money,t.received,t.facts⟩,t.received,t.received,()⟩

private theorem priorities_after (a : Accounts s) (id : Id) (day paid : Nat) (i : Side)
    (identified : s.lookup id = some i) (r : Receipt s) (run : a.payById id day paid = .ok r) :
    ∀ j, (r.after.charges j).priority = (a.charges j).priority := by
  simp only [Accounts.payById,identified,Option.elim,bind,Except.bind,pure,Except.pure] at run
  generalize he : a.prices.post _ _ _ = e at run
  cases e with
  | error => contradiction
  | ok p =>
    cases i <;> cases run <;> intro j <;> cases j <;> rfl

/-- Проведение зачисленных долей по номерам договоров. Валовый перевод
и его комиссия присутствуют только в исходной квитанции. -/
def post (a : Accounts s) (day : Nat) (shares : Amounts) : Except Unresolved (Accounts s) := do
  let first ← a.payById s.first.id day shares.first
  let second ← first.after.payById s.second.id day shares.second
  return second.after

private theorem single (a : Accounts s) (id : Id) (day paid : Nat) (i : Side)
    (identified : s.lookup id = some i) :
    ∃ r, a.payById id day paid = .ok r ∧
      r.after.debt i = ((a.debt i).settle paid (a.charges i).priority).remaining ∧
      r.after.debt (other i) = a.debt (other i) ∧
      ∀ j, (r.after.charges j).priority = (a.charges j).priority := by
  have eq := designatedResult a id day paid i identified
  cases h : a.payById id day paid with
  | error err => simp [h,Except.map] at eq
  | ok r =>
    simp [h,Except.map] at eq
    exact ⟨r,rfl,eq.1,eq.2.1,priorities_after a id day paid i identified r h⟩

theorem post_result (a : Accounts s) (day : Nat) (shares : Amounts) :
    ∃ b, post a day shares = .ok b ∧
      (∀ i, b.debt i = ((a.debt i).settle (portion shares i) (a.charges i).priority).remaining) ∧
      ∀ i, (b.charges i).priority = (a.charges i).priority := by
  obtain ⟨x,one,first,same,p⟩ := single a _ day shares.first .first (lookupContractIds s).1
  obtain ⟨y,two,second,keep,q⟩ := single x.after _ day shares.second .second (lookupContractIds s).2
  refine ⟨y.after,by simp [post,one,two,bind,Except.bind,pure,Except.pure],?_,fun i => (q i).trans (p i)⟩
  intro i
  cases i with
  | first => exact keep.trans first
  | second =>
    change x.after.debt .second = a.debt .second at same
    simpa [same,p,portion] using second

def step (a : Accounts s) (t : Transfer) : Except Unresolved (Outcome × Accounts s) := do
  let o ← book (atReceipt a t)
  let b ← post a t.received.day o.shares
  return (o,b)

theorem step_exact (a : Accounts s) (t : Transfer) (o : Outcome) (b : Accounts s)
    (h : valid (atReceipt a t)) :
    step a t = .ok (o,b) ↔ Witness (atReceipt a t) o ∧ post a t.received.day o.shares = .ok b := by
  rw [← book_exact _ h]
  cases read : book (atReceipt a t) with
  | error => simp [step,read,bind,Except.bind]
  | ok x =>
    cases posted : post a t.received.day x.shares with
    | error =>
      simp [step,read,posted,bind,Except.bind]
      intro same
      cases same
      simp [posted]
    | ok y =>
      simp [step,read,posted,bind,Except.bind,pure,Except.pure]
      intro same
      cases same
      simp [posted]

theorem step_agrees (a : Accounts s) (t : Transfer) (o : Outcome) (b : Accounts s)
    (run : step a t = .ok (o,b)) :
    b.debt = o.remaining ∧ ∀ i, (b.charges i).priority = (a.charges i).priority := by
  unfold step book at run
  cases read : PaymentDirectionConsistency.report (assessment (atReceipt a t)) (atReceipt a t).history.direction with
  | error err => simp [read,Except.map,bind,Except.bind] at run
  | ok pair =>
    obtain ⟨sh,out⟩ := pair
    obtain ⟨b',posted,debts,priorities⟩ := post_result a t.received.day sh
    simp [read,Except.map,bind,Except.bind,posted,pure,Except.pure] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨funext debts,priorities⟩

inductive Issue where
  | chronology (received : Surety.Moment)
  | payment (received : Surety.Moment) (reason : Unresolved)

def replay (a : Accounts s) (since : Surety.Moment) :
    List Transfer → Except Issue (List Outcome × Accounts s)
  | [] => .ok ([],a)
  | t :: ts => do
    if t.received.before since then throw (.chronology t.received)
    let (o,b) ← (step a t).mapError (.payment t.received)
    let (os,c) ← replay b t.received ts
    return (o :: os,c)

/-- При совпадении временных отметок порядок квитанций считается установленным
самим списком. В историю входят отдельные фактические поступления. -/
inductive Trace : Accounts s → Surety.Moment → List Transfer → List Outcome → Accounts s → Prop where
  | nil : Trace a since [] [] a
  | cons (dated : t.received.before since = false) (w : Witness (atReceipt a t) o)
      (posted : post a t.received.day o.shares = .ok b)
      (tail : Trace b t.received ts os c) : Trace a since (t :: ts) (o :: os) c

theorem replay_exact (a : Accounts s) (since) (ts : List Transfer) (os : List Outcome) (c : Accounts s) :
    replay a since ts = .ok (os,c) ↔ Trace a since ts os c := by
  induction ts generalizing a since os with
  | nil =>
    constructor
    · intro ok; cases ok; exact .nil
    · intro w; cases w; rfl
  | cons t ts ih =>
    have valid : valid (atReceipt a t) := ⟨by simp [atReceipt,Surety.Moment.before],
      by simp [atReceipt,Surety.Moment.before]⟩
    constructor
    · intro ok
      cases dated : t.received.before since <;> simp [replay,dated,throw,MonadExceptOf.throw,bind,Except.bind,pure,Except.pure] at ok
      cases run : step a t <;> simp [run,Except.mapError] at ok
      rename_i pair
      obtain ⟨o,b⟩ := pair
      obtain ⟨w,posted⟩ := (step_exact _ _ _ _ valid).mp run
      cases rest : replay b t.received ts <;> simp [rest,pure,Except.pure] at ok
      rename_i last
      obtain ⟨ys,z⟩ := last
      obtain ⟨rfl,rfl⟩ := ok
      exact .cons dated w posted ((ih _ _ _).mp rest)
    · intro trace
      cases trace with
      | cons dated w posted tail =>
        have run := (step_exact _ _ _ _ valid).mpr ⟨w,posted⟩
        have rest := (ih _ _ _).mpr tail
        simp [replay,dated,run,rest,Except.mapError,bind,Except.bind,pure,Except.pure]

theorem cash_conserved {a c : Accounts s} (history : Trace a since ts os c) :
    (os.map Outcome.debit).foldr (· + ·) 0 =
      (ts.map (fun t => t.money.senderBankFee)).foldr (· + ·) 0 +
      (os.map (fun o => o.shares.total)).foldr (· + ·) 0 + (os.map (fun o => o.accounts .unapplied)).foldr (· + ·) 0 := by
  induction history with
  | nil => rfl
  | cons _ w _ _ ih =>
    have one := w.2.2.2
    simp only [atReceipt] at one
    simp only [List.map_cons,List.foldr_cons]
    omega

/-- Общая зачисленная сумма по конкретному договору во всех ведомостях. -/
def credited (i : Side) (os : List Outcome) :=
  (os.map (fun o => portion o.shares i)).foldr (· + ·) 0

private theorem balances_after (a b : Accounts s) (t : Transfer) (o : Outcome)
    (w : Witness (atReceipt a t) o) (posted : post a t.received.day o.shares = .ok b) (i : Side) :
    (b.debt i).total + portion o.shares i = (a.debt i).total ∧
    (b.debt i).delayInterest = min (a.debt i).delayInterest (b.debt i).total := by
  have valid : valid (atReceipt a t) := by constructor <;> simp [atReceipt,Surety.Moment.before]
  have debts := (step_agrees _ _ _ _ ((step_exact _ _ _ _ valid).mpr ⟨w,posted⟩)).1
  obtain ⟨_,_,shared⟩ := w.1
  have pay := shared.1.2.2.1
  have bound : o.accounts (.debt i) + portion o.shares i = (a.debt i).total := by
    cases i <;> first | exact pay .first | exact pay .second
  have ⟨delay,total⟩ := w.2.2.1 i
  rw [debts]
  change (o.remaining i).delayInterest = delayRemaining (a.debt i) (portion o.shares i) at delay
  rw [total]
  refine ⟨bound,?_⟩
  simp only [delayRemaining] at delay
  simp only [Debt.total] at bound
  omega

theorem debt_history {a c : Accounts s} (history : Trace a since ts os c) (i : Side) :
    (c.debt i).total + credited i os = (a.debt i).total ∧
    (c.debt i).delayInterest = delayRemaining (a.debt i) (credited i os) := by
  induction history with
  | nil => simp [credited,delayRemaining]
  | cons _ w posted _ ih =>
    obtain ⟨stepTotal,stepDelay⟩ := balances_after _ _ _ _ w posted i
    obtain ⟨tailTotal,tailDelay⟩ := ih
    simp only [credited,List.map_cons,List.foldr_cons] at *
    constructor
    · omega
    · simp only [delayRemaining] at tailDelay ⊢
      simp only [Debt.total] at stepTotal stepDelay tailTotal
      omega

private def contracts : Sales Nat Unit Unit :=
  ⟨(),(),⟨1,(),1,5,.unsecured⟩,⟨2,(),1,5,.unsecured⟩,by decide⟩
private def opening : Accounts contracts := ⟨contracts.opening,{costs := 20},{}⟩
private def row (day cash : Nat) (direction : Direction Side) : Transfer :=
  ⟨⟨day,0⟩,⟨cash,3⟩,⟨.dated 5 5,.unsecured,.unsecured,fun _ => false,direction⟩⟩

theorem two_receipts :
    let first := row 7 20 (.atPayment .first)
    let second := row 8 60 .absent
    let read := fun rows => (replay opening ⟨6,0⟩ rows).map fun (os,b) =>
      (os.map Outcome.shares,os.map Outcome.debit,b.debt .first,b.debt .second)
    read [first,second] = .ok ([⟨20,0⟩,⟨30,30⟩],[23,63],⟨0,0,70,0⟩,⟨0,0,70,0⟩) ∧
    read [second] = .error (.payment second.received .fractionalUnit) ∧
    read [first,row 6 60 .absent] = .error (.chronology ⟨6,0⟩) := by
  exact ⟨rfl,rfl,rfl⟩

theorem accrued_delay_example :
    let a : Accounts contracts := {opening with first := {costs := 20,delayInterest := 10}}
    let pay := fun day cash => row day cash (.atPayment .first)
    let read := fun rows => (replay a ⟨6,0⟩ rows).map fun (os,b) =>
      (b.debt .first,b.debt .second,os.map (fun o => o.accounts .unapplied))
    read [pay 7 110] = .ok (⟨0,0,10,10⟩,⟨0,0,100,0⟩,[0]) ∧
    read [pay 7 110,pay 8 15] = .ok (⟨0,0,0,5⟩,⟨0,0,100,0⟩,[0,0]) ∧
    read [pay 7 110,pay 8 15,pay 9 10] = .ok (⟨0,0,0,0⟩,⟨0,0,100,0⟩,[0,0,5]) := by
  exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.SplitTransferBook
