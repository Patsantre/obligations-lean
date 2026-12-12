import Audit.CalendarPaymentHistory

namespace Obligations.Audit.CalendarPaymentInterest
open Consistency DatedPaymentConsistency PaymentAllocation CalendarPaymentHistory

def amount (v : Amounts) : Side → Nat
  | .first => v.first
  | .second => v.second

private def payments (rows : List Delay.Entry) : List RecipientPayment.AmountOnDay :=
  rows.map fun r => ⟨r.when.day,r.amount⟩

private theorem total_cons (r : Delay.Entry) (rs : List Delay.Entry) (day : Nat) :
    Security.totalBy (payments (r :: rs)) day =
      (if r.when.day ≤ day then r.amount else 0) + Security.totalBy (payments rs) day := by
  let step := fun (n : Nat) (e : RecipientPayment.AmountOnDay) => if e.day ≤ day then n + e.amount else n
  have shift (xs : List RecipientPayment.AmountOnDay) (n m : Nat) :
      xs.foldl step (n+m) = n + xs.foldl step m := by
    induction xs generalizing m with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x.day ≤ day <;> simp only [List.foldl_cons,step,h,if_true,if_false,Nat.add_assoc] <;> apply ih
  change (payments rs).foldl step (step 0 ⟨r.when.day,r.amount⟩) = _ + (payments rs).foldl step 0
  by_cases h : r.when.day ≤ day <;> simp [step,h] <;> exact shift _ _ 0

private theorem close_totals (trace : Trace c start es last) (side : Side) (day : Nat)
    (past : ∀ e ∈ es, e.stamp.day ≤ day) :
    amount last.remaining side + Security.totalBy (payments (last.rows side)) day =
      amount start.remaining side + Security.totalBy (payments (start.rows side)) day := by
  induction trace with
  | nil => rfl
  | @entry b e es last o w _ ih =>
    have tail := ih (fun x hx => past x (.tail _ hx))
    have credit := w.1.1.1 side
    have head := past e (.head _)
    cases side with
    | first =>
      change _ = o.2 (.debt .first) + Security.totalBy (payments (⟨e.stamp,o.1.first⟩ :: b.rows .first)) day at tail
      change o.2 (.debt .first) + o.1.first = b.remaining.first at credit
      rw [total_cons,if_pos head] at tail
      simp only [amount] at *; omega
    | second =>
      change _ = o.2 (.debt .second) + Security.totalBy (payments (⟨e.stamp,o.1.second⟩ :: b.rows .second)) day at tail
      change o.2 (.debt .second) + o.1.second = b.remaining.second at credit
      rw [total_cons,if_pos head] at tail
      simp only [amount] at *; omega

private theorem future_totals (trace : Trace c start es last) (side : Side) (day : Nat)
    (future : ∀ e ∈ es, day < e.stamp.day) :
    Security.totalBy (payments (last.rows side)) day = Security.totalBy (payments (start.rows side)) day := by
  induction trace with
  | nil => rfl
  | @entry b e es last o _ _ ih =>
    rw [ih (fun x hx => future x (.tail _ hx))]
    change Security.totalBy (payments (_ :: _)) day = _
    rw [total_cons]
    simp [Nat.not_le_of_lt (future e (.head _))]

def dueDay (c : Case) (side : Side) :=
  let p := match side with | .first => c.first | .second => c.second
  c.calendar.lastDay (p.date + p.count)

def principalSchedule (c : Case) (side : Side) (key : K) (debtor creditor : P)
    (opened : Nat) (last : Book) : Security.Installments K P :=
  let due := dueDay c side
  let principal := amount c.balances side
  ⟨key,debtor,creditor,opened,principal,[⟨due,principal⟩],by simp [List.foldl],payments (last.rows side)⟩

theorem due_at_close (c : Case) (side : Side) (key : K) (debtor creditor : P) (opened day : Nat)
    (early : Trace c ⟨c.balances,0,fun _ => []⟩ before mid) (late : Trace c mid afterEvents last)
    (past : ∀ e ∈ before, e.stamp.day ≤ day) (future : ∀ e ∈ afterEvents, day < e.stamp.day) :
    ((principalSchedule c side key debtor creditor opened last).position day).due =
      if opened ≤ day ∧ dueDay c side ≤ day then amount mid.remaining side else 0 := by
  have balance := close_totals early side day past
  change amount mid.remaining side + Security.totalBy (payments (mid.rows side)) day = amount c.balances side + 0 at balance
  have same := future_totals late side day future
  simp only [principalSchedule,Security.Installments.position,Security.Installments.positionAfterReturns,
    Nat.sub_zero]
  rw [same]
  change min (if day < opened then 0 else _) (Security.totalBy [⟨dueDay c side,amount c.balances side⟩] day - _) = _
  have posted : amount c.balances side - Security.totalBy (payments (mid.rows side)) day = amount mid.remaining side := by omega
  have scheduled : Security.totalBy [⟨dueDay c side,amount c.balances side⟩] day =
      (if dueDay c side ≤ day then amount c.balances side else 0) := by simp [Security.totalBy]
  rw [scheduled,posted]
  by_cases live : opened ≤ day <;> by_cases due : dueDay c side ≤ day <;>
    simp_all [Nat.not_lt_of_ge,Nat.lt_of_not_ge] <;> split <;> omega

def chronological : List Event → Prop
  | [] => True
  | e :: es => (∀ r ∈ es, e.stamp.day ≤ r.stamp.day) ∧ chronological es

private theorem partition_days (es : List Event) (day : Nat) (ordered : chronological es) :
    es = es.filter (fun e => e.stamp.day ≤ day) ++ es.filter (fun e => day < e.stamp.day) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.stamp.day ≤ day
    · simpa [List.filter,h,Nat.not_lt_of_ge h] using congrArg (e :: ·) (ih ordered.2)
    · have afterAll (x : Event) (hx : x ∈ es) : day < x.stamp.day := by have := ordered.1 x hx; omega
      have filters (xs : List Event) (later : ∀ x ∈ xs, day < x.stamp.day) :
          xs.filter (fun x => x.stamp.day ≤ day) = [] ∧ xs.filter (fun x => day < x.stamp.day) = xs := by
        induction xs with
        | nil => exact ⟨rfl,rfl⟩
        | cons x xs ih =>
          obtain ⟨one,two⟩ := ih (fun y hy => later y (.tail _ hy))
          have hx := later x (.head _)
          simp [List.filter,hx,Nat.not_le_of_lt hx,one,two]
      obtain ⟨one,two⟩ := filters es afterAll
      simp [List.filter,h,Nat.lt_of_not_ge h,one,two]

/-- База процентов в начале дня получается из тех же зачислений, которые
определили остаток соответствующего требования к концу предыдущего дня. -/
theorem next_interest_base (c : Case) (side : Side) (contract key episode currency district : K)
    (debtor creditor : P) (opened day : Nat) (horizon : Surety.Moment)
    (rates : Damages.DefaultInterest.Rates K) (liability : Nat → Penalty.Liability)
    (run : Trace c ⟨c.balances,0,fun _ => []⟩ es last) (ordered : chronological es) :
    let debt := principalSchedule c side key debtor creditor opened last
    let account := Damages.DefaultInterest.ofInstallments contract episode currency district debt
      (max opened (dueDay c side) + 1) horizon rates liability
    ∃ mid, replay c ⟨c.balances,0,fun _ => []⟩ (es.filter fun e => e.stamp.day ≤ day) = .ok mid ∧
      account.incident.breachOn (day+1) =
        (if opened ≤ day ∧ dueDay c side ≤ day ∧ amount mid.remaining side ≠ 0
         then some (amount mid.remaining side) else none) := by
  intro debt account
  obtain ⟨mid,left,right⟩ := split_trace _ _ ((partition_days es day ordered) ▸ run)
  refine ⟨mid,(replay_exact ..).mpr left,?_⟩
  have due := due_at_close c side key debtor creditor opened day left right
    (fun e he => of_decide_eq_true (List.mem_filter.mp he).2)
    (fun e he => of_decide_eq_true (List.mem_filter.mp he).2)
  change (if (debt.position day).due = 0 then none else some (debt.position day).due) = _
  change (debt.position day).due = _ at due
  rw [due]
  by_cases live : opened ≤ day ∧ dueDay c side ≤ day <;>
    by_cases zero : amount mid.remaining side = 0 <;> simp_all [and_assoc] <;> split <;> simp_all <;> omega

/-- Независимый расчёт дневной базы непосредственно по квитанциям. -/
def dailyBase (c : Case) (side : Side) (opened : Nat) (events : List Event) :
    Nat → Except Unresolved (Option Nat)
  | 0 => .ok none
  | day+1 =>
    (replay c ⟨c.balances,0,fun _ => []⟩ (events.filter fun e => e.stamp.day ≤ day)).map fun mid =>
      if opened ≤ day ∧ dueDay c side ≤ day ∧ amount mid.remaining side ≠ 0
      then some (amount mid.remaining side) else none

private theorem filter_day_units (events : List Event) (k day : Nat) :
    (events.map (fun e => e.inUnits k)).filter (fun e => e.stamp.day ≤ day) =
      (events.filter (fun e => e.stamp.day ≤ day)).map (fun e => e.inUnits k) := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.stamp.day ≤ day <;> simp [Event.inUnits,List.filter,h] at ih ⊢ <;> exact ih

/-- База в начале каждого дня согласована в любых двух точных единицах
учёта. Отсутствие просроченного остатка сохраняется как отдельный ответ. -/
theorem daily_base_units_agree (c : Case) (events : List Event) (ordered : chronological events)
    (side : Side) (opened day : Nat) (k n : Nat) (hk : 0 < k) (hn : 0 < n)
    (left : replay c (bookInUnits ⟨c.balances,0,fun _ => []⟩ k)
      (events.map (fun e => e.inUnits k)) = .ok x)
    (right : replay c (bookInUnits ⟨c.balances,0,fun _ => []⟩ n)
      (events.map (fun e => e.inUnits n)) = .ok y) :
    let read := fun m => dailyBase {c with balances := CalendarPaymentFamily.scaleAmounts m c.balances}
      side opened (events.map (fun e => e.inUnits m)) day
    ∃ a b, read k = .ok a ∧ read n = .ok b ∧ a.map (n*·) = b.map (k*·) := by
  intro read
  cases day with
  | zero => exact ⟨none,none,rfl,rfl,rfl⟩
  | succ day =>
    let pre := events.filter fun e => e.stamp.day ≤ day
    let rest := events.filter fun e => day < e.stamp.day
    have parts : events = pre ++ rest := partition_days events day ordered
    rw [parts] at left right
    obtain ⟨midK,midN,firstK,firstN,same,_,_⟩ := prefix_unit_agreement c _ pre rest k n n k
      (Nat.mul_comm ..) left right
    have one := (replay_exact ..).mpr firstK
    have two := (replay_exact ..).mpr firstN
    have share : n*amount midK.remaining side = k*amount midN.remaining side := by
      cases side with
      | first => exact congrArg (fun book : Book => book.remaining.first) same
      | second => exact congrArg (fun book : Book => book.remaining.second) same
    have observation (m : Nat) (mid : Book)
        (posted : replay c (bookInUnits ⟨c.balances,0,fun _ => []⟩ m) (pre.map (fun e => e.inUnits m)) = .ok mid) :
        read m = .ok (if opened ≤ day ∧ dueDay c side ≤ day ∧ amount mid.remaining side ≠ 0
          then some (amount mid.remaining side) else none) := by
      dsimp only [read,dailyBase]
      rw [filter_day_units]
      change (replay c (bookInUnits ⟨c.balances,0,fun _ => []⟩ m) (pre.map (fun e => e.inUnits m))).map _ = _
      rw [posted]; rfl
    refine ⟨_,_,observation k midK one,observation n midN two,?_⟩
    have zero : amount midK.remaining side = 0 ↔ amount midN.remaining side = 0 := by
      constructor
      · intro h; rw [h,Nat.mul_zero] at share
        exact (Nat.mul_eq_zero.mp share.symm).resolve_left (Nat.ne_of_gt hk)
      · intro h; rw [h,Nat.mul_zero] at share
        exact (Nat.mul_eq_zero.mp share).resolve_left (Nat.ne_of_gt hn)
    by_cases active : opened ≤ day ∧ dueDay c side ≤ day ∧ amount midK.remaining side ≠ 0
    · have other : opened ≤ day ∧ dueDay c side ≤ day ∧ amount midN.remaining side ≠ 0 :=
        ⟨active.1,active.2.1,fun h => active.2.2 (zero.mpr h)⟩
      rw [if_pos active,if_pos other]
      exact congrArg some share
    · have other : ¬ (opened ≤ day ∧ dueDay c side ≤ day ∧ amount midN.remaining side ≠ 0) :=
        fun h => active ⟨h.1,h.2.1,fun z => h.2.2 (zero.mp z)⟩
      rw [if_neg active,if_neg other]
      rfl

theorem dailyBase_exact (c : Case) (side : Side) (contract key episode currency district : K)
    (debtor creditor : P) (opened : Nat) (horizon : Surety.Moment)
    (rates : Damages.DefaultInterest.Rates K) (liability : Nat → Penalty.Liability)
    (run : Trace c ⟨c.balances,0,fun _ => []⟩ es last) (ordered : chronological es) (d : Nat) :
    let debt := principalSchedule c side key debtor creditor opened last
    let account := Damages.DefaultInterest.ofInstallments contract episode currency district debt
      (max opened (dueDay c side) + 1) horizon rates liability
    dailyBase c side opened es d = .ok (account.incident.breachOn d) := by
  cases d with
  | zero => rfl
  | succ day =>
    obtain ⟨mid,hm,base⟩ := next_interest_base c side contract key episode currency district
      debtor creditor opened day horizon rates liability run ordered
    simp [dailyBase,hm,Except.map,base]

/-- В деле с установленными ставками, ответственностью и прочими
предпосылками модели гл. 5 § 4 полный расчёт требований использует
те же дневные базы, что и хронологическая ведомость. -/
theorem interest_with_calendar [DecidableEq K] [DecidableEq P]
    (c : Case) (side : Side) (contract key episode currency district : K)
    (debtor creditor : P) (opened : Nat) (horizon : Surety.Moment)
    (rates : Damages.DefaultInterest.Rates K) (liability : Nat → Penalty.Liability)
    (run : replay c ⟨c.balances,0,fun _ => []⟩ es = .ok last) (ordered : chronological es)
    (a : Assessment (DefaultInterestConsistency.History K P) Unit) :
    let debt := principalSchedule c side key debtor creditor opened last
    let account := Damages.DefaultInterest.ofInstallments contract episode currency district debt
      (max opened (dueDay c side) + 1) horizon rates liability
    let joined := {a with history := {a.history with account := account}}
    (DefaultInterestConsistency.model K P).admissible joined →
      ∃ out, Composition.Witness (DefaultInterestConsistency.model K P) joined out ∧
        Trace c ⟨c.balances,0,fun _ => []⟩ es last ∧
        ∀ day, dailyBase c side opened es day = .ok (joined.history.account.incident.breachOn day) := by
  intro debt account joined valid
  obtain ⟨out,w⟩ := DefaultInterestConsistency.interest_realizable joined valid
  have trace := (replay_exact ..).mp run
  exact ⟨out,w,trace,dailyBase_exact c side contract key episode currency district debtor creditor
    opened horizon rates liability trace ordered⟩

private def contracts : Case := ⟨{},⟨10,1,by decide⟩,⟨10,2,by decide⟩,
  .securedOtherwise,.unsecured,.absent,⟨100,100⟩,0⟩
private def receipts : List Event := [⟨⟨11,0⟩,60,.absent⟩,⟨⟨12,1⟩,30,.absent⟩]

private def proportionalBase (m day : Nat) :=
  dailyBase {contracts with second := contracts.first, firstSecurity := .unsecured, balances := ⟨2*m,m⟩} .first 10 [⟨⟨11,0⟩,m,.absent⟩] day

example : proportionalBase 3 11 = .ok none ∧ proportionalBase 6 11 = .ok none ∧
    proportionalBase 3 12 = .ok (some 4) ∧ proportionalBase 6 12 = .ok (some 8) ∧
    proportionalBase 1 12 = .error .fractionalUnit := ⟨rfl,rfl,rfl,rfl,rfl⟩

example : dailyBase contracts .first 10 receipts 12 = .ok (some 40) ∧
    dailyBase contracts .second 10 receipts 12 = .ok none ∧
    dailyBase contracts .second 10 receipts 13 = .ok (some 70) ∧
    dailyBase {contracts with calendar := ⟨[11]⟩} .first 10 receipts 12 = .ok none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.CalendarPaymentInterest
