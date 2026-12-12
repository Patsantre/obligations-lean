import Obligations.Discharge

namespace Obligations.Audit.ScheduleBalance
open Surety (Moment)

private theorem covered_empty (p : Subsidiary.Portion) : p.covered [] = 0 := by
  unfold Subsidiary.Portion.covered Subsidiary.Portion.pieces
  simp [List.eraseDups,List.eraseDups.loop]
  split <;> simp_all [List.foldl,Id.run] <;> rfl

private theorem current_stock [DecidableEq K] [DecidableEq P] (s : Delay.Schedule K P)
    (cut seen : Moment) (clock : seen.before cut = false) (complete : s.completeThrough.before cut = false) :
    let c : Delay.Case K P := {schedule := s}
    let stock := (s.portions .atEvent cut).1
    (c.position c.whole cut seen).map Delay.Position.outstanding = .ok (stock.hi - stock.lo) := by
  dsimp only
  simp [Delay.Case.position,Delay.Case.boundedPosition,Delay.Case.accountedPosition,Delay.Case.classifyEnds,Delay.Case.whole,clock,complete,List.isEmpty,Nat.not_lt_zero,covered_empty,pure,Except.pure,bind,Except.bind,Except.map]

  change min s.units (s.portions .atEvent cut).1.hi - max 0 (s.portions .atEvent cut).1.lo = _
  simp [Delay.Schedule.portions]
  split <;> omega

/-- Книга с одной обязанностью и исполнениями из её графика. -/
def book (s : Delay.Schedule K P) (divisible : Bool) : Discharge.Book K P :=
  {duties := [⟨{schedule := s},divisible⟩]}

theorem remaining_in_book [DecidableEq K] [DecidableEq P] (s : Delay.Schedule K P) (divisible : Bool)
    (duties : List (Discharge.Duty K P)) (cut seen : Moment)
    (found : (Discharge.Book.mk duties [] [] [] []).findDuty (Discharge.Target.ofRef s.ref) =
      .ok ⟨{schedule := s},divisible⟩)
    (clock : seen.before cut = false) (complete : s.completeThrough.before cut = false) :
    let stock := (s.portions .atEvent cut).1
    (Discharge.Book.mk duties [] [] [] []).remaining (Discharge.Target.ofRef s.ref) cut seen =
      .ok (stock.hi-stock.lo) := by
  let d : Discharge.Duty K P := ⟨{schedule := s},divisible⟩
  let key := Discharge.Target.ofRef s.ref
  let atCut : Delay.Case K P := {schedule := {s with completeThrough := cut}}
  have hist : (Discharge.Book.mk duties [] [] [] []).history key cut seen = .ok atCut := by
    unfold Discharge.Book.history
    rw [found]
    simp [Discharge.Duty.readHistory,Discharge.Duty.readRecordedHistory,Except.map,book,d,clock,complete,
      List.eraseDups,List.eraseDups.loop,bind,Except.bind,pure,Except.pure]
    rfl
  change (Discharge.Book.mk duties [] [] [] []).remaining key cut seen = _
  unfold Discharge.Book.remaining
  rw [found,hist]
  have extent : d.range .whole = .ok d.case.whole := by simp [Discharge.Duty.range,d,Delay.Case.whole]
  simp only [extent,bind,Except.bind,pure,Except.pure]
  exact current_stock atCut.schedule cut seen clock (by simp [atCut,Moment.before])

theorem remaining [DecidableEq K] [DecidableEq P] (s : Delay.Schedule K P) (divisible : Bool)
    (cut seen : Moment) (clock : seen.before cut = false) (complete : s.completeThrough.before cut = false) :
    let stock := (s.portions .atEvent cut).1
    (book s divisible).remaining (Discharge.Target.ofRef s.ref) cut seen = .ok (stock.hi-stock.lo) := by
  apply remaining_in_book s divisible
  · simp [Discharge.Book.findDuty,Discharge.Duty.target,pure,Except.pure]
  · exact clock
  · exact complete

/-- Одна неделимая обязанность. В день полного исполнения остаток меняется
именно в момент проводки, включая саму границу. -/
theorem dated_remaining [DecidableEq K] [DecidableEq P] (contract duty episode : K)
    (d : DatedDuty P A) (opens horizon cut seen : Moment) (order : Nat)
    (opened : cut.before opens = false) (clock : seen.before cut = false)
    (complete : horizon.before cut = false) :
    let s := Delay.Schedule.ofDatedDuty contract duty episode d opens horizon order
    (book s false).remaining (Discharge.Target.ofRef s.ref) cut seen =
      .ok (match d.history with
        | .pending => 1
        | .fulfilled e => if cut.before ⟨e.day,order⟩ then 1 else 0) := by
  dsimp only
  rw [remaining (Delay.Schedule.ofDatedDuty contract duty episode d opens horizon order) false cut seen clock complete]
  cases h : d.history with
  | pending => simp [Delay.Schedule.ofDatedDuty,Delay.Schedule.portions,h,Delay.Side.reached,opened]; rfl
  | fulfilled e =>
    simp [Delay.Schedule.ofDatedDuty,Delay.Schedule.portions,h,Delay.Side.reached,opened]
    let unit := if !cut.before ⟨e.day,order⟩ then 1 else 0
    change max (min 1 unit) 1 - min 1 unit = _
    cases paid : cut.before ⟨e.day,order⟩ <;> simp [unit,paid]

/-- Запись, принятая при проверке квитанций, относится к данному делу и уже
существовала на дату среза. -/
theorem accepted_receipt [DecidableEq K] [DecidableEq P] (f : Damages.File K P)
    (cut seen : Moment) (includeCredit : Damages.Credit K → Bool) (out : List (Damages.Receipt K P))
    (run : f.entries cut seen includeCredit = .ok out) :
    ∀ x ∈ out, x ∈ f.receipts ∧ x.ref = f.ref ∧ cut.before x.when = false := by
  let rows := f.receipts.filter (fun row => row.ref == f.ref && !cut.before row.when)
  suffices ∀ x ∈ out, x ∈ rows by
    intro x h
    simpa [rows,List.mem_filter,and_assoc] using this x h
  have fromRun (step : Damages.Receipt K P → List (Damages.Receipt K P) →
        Except (Damages.Issue K) (ForInStep (List (Damages.Receipt K P))))
      (ok : (List.forIn.loop step rows []).bind (fun rs => .ok rs) = .ok out)
      (shape : ∀ x acc, (∃ e, step x acc = .error e) ∨ step x acc = .ok (.yield acc) ∨
        step x acc = .ok (.yield (x :: acc))) : ∀ x ∈ out, x ∈ rows := by
    have loop (xs acc : List (Damages.Receipt K P)) (done : List.forIn.loop step xs acc = .ok out) :
        ∀ x ∈ out, x ∈ xs ∨ x ∈ acc := by
      induction xs generalizing acc with
      | nil => cases done; simp
      | cons y ys ih =>
        rcases shape y acc with ⟨e,fail⟩ | keep | add
        · simp [List.forIn.loop,fail,bind,Except.bind] at done
        · have tail := ih acc (by simpa [List.forIn.loop,keep,bind,Except.bind] using done)
          intro x h
          simpa [List.mem_cons,or_assoc] using (Or.inr (tail x h) : x = y ∨ _)
        · have tail := ih (y :: acc) (by simpa [List.forIn.loop,add,bind,Except.bind] using done)
          intro x h
          simpa [List.mem_cons,or_assoc,or_left_comm,or_comm] using tail x h
    cases actual : List.forIn.loop step rows [] with
    | error e => simp [actual,Except.bind] at ok
    | ok picked => simp [actual,Except.bind] at ok; subst picked; simpa using loop rows [] actual
  apply fromRun _ run
  intro row acc
  dsimp only
  repeat' first | split | simp only [bind,Except.bind,pure,Except.pure] | exact Or.inr (Or.inl rfl) |
    exact Or.inr (Or.inr rfl) | exact Or.inl ⟨_,rfl⟩
  all_goals simp

/-- Денежная обязанность, оценённая на одном срезе. Даты оплат взяты из
проверенных квитанций, начальная сумма соответствует оценке на этот срез. -/
def receiptSchedule [DecidableEq K] (ref : Damages.Ref K P) (kind : Damages.Credit K)
    (gross : Nat) (cut : Moment) (rows : List (Damages.Receipt K P)) : Delay.Schedule K P :=
  ⟨ref,cut,gross,[],(rows.filter (fun r => r.credit == kind)).map (fun r => ⟨r.when,r.amount⟩),cut⟩

theorem receipt_balance [DecidableEq K] [DecidableEq P] (ref : Damages.Ref K P) (kind : Damages.Credit K)
    (gross : Nat) (cut seen : Moment) (rows : List (Damages.Receipt K P))
    (duties : List (Discharge.Duty K P))
    (found : (Discharge.Book.mk duties [] [] [] []).findDuty (Discharge.Target.ofRef ref) =
      .ok ⟨{schedule := receiptSchedule ref kind gross cut rows},true⟩)
    (timely : ∀ r ∈ rows, cut.before r.when = false) (clock : seen.before cut = false) :
    (Discharge.Book.mk duties [] [] [] []).remaining (Discharge.Target.ofRef ref) cut seen = .ok (gross - Damages.sumCredits rows kind) := by
  let s := receiptSchedule ref kind gross cut rows
  change (Discharge.Book.mk duties [] [] [] []).remaining (Discharge.Target.ofRef s.ref) cut seen = _
  rw [remaining_in_book s true duties cut seen found clock (by simp [s,receiptSchedule,Moment.before])]
  let entries (xs : List (Damages.Receipt K P)) :=
    (xs.filter (fun r => r.credit == kind)).map (fun r => (⟨r.when,r.amount⟩ : Delay.Entry))
  have posted (xs : List (Damages.Receipt K P)) (h : ∀ r ∈ xs, cut.before r.when = false) (n : Nat) :
      (entries xs).foldl (fun v e => if Delay.Side.atEvent.reached cut e.when then v+e.amount else v) n =
      xs.foldl (fun v r => if r.credit == kind then v+r.amount else v) n := by
    induction xs generalizing n with
    | nil => rfl
    | cons x xs ih =>
      have tail := ih (fun r hr => h r (List.Mem.tail _ hr))
      cases eq : x.credit == kind <;>
        simp [entries,List.filter,eq,List.foldl,Delay.Side.reached,h x (List.Mem.head _)] at * <;> apply tail
  have self : cut.before cut = false := by simp [Moment.before]
  simp [Delay.Schedule.portions,Delay.Side.reached,s,receiptSchedule,self]
  let applied := (entries rows).foldl (fun v e => if Delay.Side.atEvent.reached cut e.when then v+e.amount else v) 0
  change max (min gross applied) gross - min gross applied = _
  rw [show applied = Damages.sumCredits rows kind from posted rows timely 0]
  change max (min gross (Damages.sumCredits rows kind)) gross - min gross (Damages.sumCredits rows kind) = _
  omega

end Obligations.Audit.ScheduleBalance
