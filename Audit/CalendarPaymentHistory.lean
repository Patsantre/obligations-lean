import Audit.CalendarPaymentFamily
import Audit.PaymentHistoryConsistency

namespace Obligations.Audit.CalendarPaymentHistory
open Consistency DatedPaymentConsistency PaymentAllocation CalendarPaymentFamily
open Surety (Moment)

structure Event where
  stamp : Moment
  amount : Nat
  direction : Direction Side

abbrev Book := PaymentHistoryConsistency.Account

private def assess (c : Case) (b : Amounts) (e : Event) : Assessment Case Unit :=
  ⟨{c with balances := b,paid := e.amount,direction := e.direction},e.stamp,e.stamp,()⟩

def toReceipt (c : Case) (e : Event) : PaymentHistoryConsistency.Receipt :=
  let a := assess c c.balances e
  ⟨e.stamp,(receipt e.stamp.day a).history.order,e.amount⟩

private def advance (b : Book) (e : Event) (o : Ledger) : Book :=
  ⟨⟨o.2 (.debt .first),o.2 (.debt .second)⟩,b.unapplied + o.2 .unapplied,
    fun k => ⟨e.stamp,match k with | .first => o.1.first | .second => o.1.second⟩ :: b.rows k⟩

/-- Для каждой квитанции порядок определяется на момент её получения.
Свободный остаток учитывается отдельно и не зачисляется повторно. -/
inductive Trace (c : Case) : Book → List Event → Book → Prop where
  | nil (b) : Trace c b [] b
  | entry {b e es last} (o : Ledger)
      (laws : Composition.Witness (family e.stamp.day) (assess c b.remaining e) o)
      (tail : Trace c (advance b e o) es last) : Trace c b (e :: es) last

def replay (c : Case) (b : Book) (events : List Event) :=
  PaymentHistoryConsistency.postReceipts b (events.map (toReceipt c))

private theorem step (c : Case) (b : Book) (e : Event) (es : List Event) :
    replay c b (e :: es) = (post (assess c b.remaining e)).bind
      (fun o => replay c (advance b e o) es) := by
  let a := assess c b.remaining e
  let h := (receipt e.stamp.day a).history
  cases run : h.order.credit b.remaining e.amount with
  | error err =>
    change ((h.order.credit b.remaining e.amount).bind _).bind _ =
      ((h.order.credit b.remaining e.amount).map _).bind _
    rw [run]; rfl
  | ok d =>
    change ((h.order.credit b.remaining e.amount).bind _).bind _ =
      ((h.order.credit b.remaining e.amount).map _).bind _
    rw [run]
    rfl

/-- Для каждой исходной квитанции указываются обе зачтённые доли в порядке
журнала. В книге новые записи хранятся от поздних к ранним. -/
structure CreditLine where
  payment : Event
  shares : Amounts

def CreditLine.entry (line : CreditLine) (side : Side) : Delay.Entry :=
  ⟨line.payment.stamp,match side with | .first => line.shares.first | .second => line.shares.second⟩

def CreditLine.excess (line : CreditLine) := line.payment.amount - line.shares.total

def CreditsExplain (before after : Book) (events : List Event) (lines : List CreditLine) : Prop :=
  lines.map CreditLine.payment = events ∧
  (∀ line ∈ lines, line.shares.total ≤ line.payment.amount) ∧
  after.unapplied = before.unapplied + (lines.map CreditLine.excess).foldr Nat.add 0 ∧
  ∀ side, let entries := lines.map (fun line => line.entry side)
    after.rows side = entries.reverse ++ before.rows side ∧
    (match side with | .first => after.remaining.first | .second => after.remaining.second) +
      (entries.map Delay.Entry.amount).foldr Nat.add 0 =
      (match side with | .first => before.remaining.first | .second => before.remaining.second)

/-- Каждая заявленная доля проверяется по семейству параграфов на остатках,
существовавших непосредственно перед этой квитанцией. -/
inductive PostedLines (c : Case) : Book → List CreditLine → Book → Prop where
  | nil (b) : PostedLines c b [] b
  | entry {b e lines last} (o : Ledger)
      (laws : Composition.Witness (family e.stamp.day) (assess c b.remaining e) o)
      (tail : PostedLines c (advance b e o) lines last) : PostedLines c b (⟨e,o.1⟩ :: lines) last

theorem trace_posted_credits (trace : Trace c before es after) : ∃ lines, PostedLines c before lines after ∧ CreditsExplain before after es lines := by
  induction trace with
  | nil =>
    exact ⟨[],.nil _,rfl,by simp,rfl,by intro side; exact ⟨rfl,rfl⟩⟩
  | @entry b e es last o w _ ih =>
    obtain ⟨lines,posted,source,bounded,excess,debts⟩ := ih
    let line : CreditLine := ⟨e,o.1⟩
    obtain ⟨balance,unused⟩ := w.1.1
    change o.2 .unapplied + o.1.total = e.amount at unused
    refine ⟨line :: lines,.entry o w posted,by simp [source,line],?_,?_,?_⟩
    · intro x member
      rcases List.mem_cons.mp member with rfl | later
      · dsimp [line]; omega
      · exact bounded x later
    · change last.unapplied = b.unapplied + ((e.amount-o.1.total) + _)
      change last.unapplied = (b.unapplied + o.2 .unapplied) + _ at excess
      omega
    · intro side
      obtain ⟨written,sum⟩ := debts side
      have reduced := balance side
      cases side with
      | first =>
        change o.2 (.debt .first) + o.1.first = b.remaining.first at reduced
        constructor
        · simpa [List.reverse_cons,List.append_assoc,line,CreditLine.entry,advance] using written
        · change last.remaining.first + (o.1.first + _) = b.remaining.first
          change last.remaining.first + _ = o.2 (.debt .first) at sum
          rw [Nat.add_left_comm, sum, Nat.add_comm]
          exact reduced
      | second =>
        change o.2 (.debt .second) + o.1.second = b.remaining.second at reduced
        constructor
        · simpa [List.reverse_cons,List.append_assoc,line,CreditLine.entry,advance] using written
        · change last.remaining.second + (o.1.second + _) = b.remaining.second
          change last.remaining.second + _ = o.2 (.debt .second) at sum
          rw [Nat.add_left_comm, sum, Nat.add_comm]
          exact reduced

theorem trace_credits (trace : Trace c before es after) : ∃ lines, CreditsExplain before after es lines := by
  obtain ⟨lines,_,explained⟩ := trace_posted_credits trace
  exact ⟨lines,explained⟩

theorem credits_unique (a : CreditsExplain before after es xs) (b : CreditsExplain before after es ys) :
    xs = ys := by
  have events := a.1.trans b.1.symm
  have entries (side) : xs.map (fun line => line.entry side) = ys.map (fun line => line.entry side) := by
    have eq := List.append_cancel_right ((a.2.2.2 side).1.symm.trans (b.2.2.2 side).1)
    simpa using congrArg List.reverse eq
  have first := entries .first
  have second := entries .second
  clear a b entries
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨ep,et⟩ := List.cons.inj events
      obtain ⟨fp,ft⟩ := List.cons.inj first
      obtain ⟨sp,st⟩ := List.cons.inj second
      have same : x = y := by
        cases x with
        | mk xe xv =>
          cases y with
          | mk ye yv =>
            cases xv; cases yv
            cases ep
            cases fp
            cases sp
            rfl
      rw [same,ih et ft st]

inductive CreditIssue where
  | unresolved (payment : Event) (reason : Unresolved)
  | wrongShares (reported : CreditLine) (calculated : Amounts)

/-- Ошибка указывает первую спорную квитанцию. Суммы пересчитываются по
назначению и календарю до перехода к следующей строке. -/
def checkCredits (c : Case) (b : Book) : List CreditLine → Except CreditIssue Book
  | [] => .ok b
  | line :: rest => do
    let e := line.payment
    let o ← (post (assess c b.remaining e)).mapError (CreditIssue.unresolved e)
    if line.shares = o.1 then checkCredits c (advance b e o) rest else
      .error (.wrongShares line o.1)

theorem checkCredits_exact (c : Case) (b last : Book) (lines : List CreditLine) :
    checkCredits c b lines = .ok last ↔ PostedLines c b lines last := by
  induction lines generalizing b with
  | nil =>
    constructor
    · intro h; cases h; exact .nil _
    · intro h; cases h; rfl
  | cons line rest ih =>
    obtain ⟨e,shares⟩ := line
    let a := assess c b.remaining e
    have clock : a.knownThrough.before a.cut = false := by simp [a,assess,Moment.before]
    constructor
    · intro run
      cases h : post a with
      | error => simp [checkCredits,← show a = assess c b.remaining e from rfl,h,Except.mapError,bind,Except.bind] at run
      | ok o =>
        by_cases same : shares = o.1
        · subst shares
          apply PostedLines.entry o ((post_exact a clock o).mp h)
          apply (ih _).mp
          simpa [checkCredits,← show a = assess c b.remaining e from rfl,h,Except.mapError,bind,Except.bind] using run
        · simp [checkCredits,← show a = assess c b.remaining e from rfl,h,same,Except.mapError,bind,Except.bind] at run
    · intro posted
      cases posted with
      | entry o laws tail =>
        have h := (post_exact a clock o).mpr laws
        simpa [checkCredits,← show a = assess c b.remaining e from rfl,h,Except.mapError,bind,Except.bind] using
          (ih _).mpr tail

theorem checkCredits_append (c : Case) (b : Book) (xs ys : List CreditLine) :
    checkCredits c b (xs ++ ys) = (checkCredits c b xs).bind (fun mid => checkCredits c mid ys) := by
  induction xs generalizing b with
  | nil => rfl
  | cons line xs ih =>
    cases h : post (assess c b.remaining line.payment) with
    | error => simp [checkCredits,h,Except.mapError,bind,Except.bind]
    | ok o =>
      by_cases same : line.shares = o.1 <;> simp [checkCredits,h,same,Except.mapError,bind,Except.bind,ih]

/-- Неразрешённая проводка сохраняет причину основного расчёта. При ошибке
долей календарная модель устанавливает отличающееся распределение. -/
inductive LineFailure (c : Case) (b : Book) (line : CreditLine) : CreditIssue → Prop where
  | unresolved (reason) : post (assess c b.remaining line.payment) = .error reason →
      LineFailure c b line (.unresolved line.payment reason)
  | wrong (o : Ledger) : Composition.Witness (family line.payment.stamp.day) (assess c b.remaining line.payment) o →
      line.shares ≠ o.1 → LineFailure c b line (.wrongShares line o.1)

theorem line_failure_exact (line : CreditLine) :
    checkCredits c b [line] = .error issue ↔ LineFailure c b line issue := by
  let a := assess c b.remaining line.payment
  have clock : a.knownThrough.before a.cut = false := by simp [a,assess,Moment.before]
  constructor
  · intro run
    cases computed : post a with
    | error reason =>
      simp only [checkCredits,← show a = assess c b.remaining line.payment from rfl,computed,Except.mapError,
        bind,Except.bind,Except.error.injEq] at run
      exact run ▸ LineFailure.unresolved reason computed
    | ok o =>
      by_cases same : line.shares = o.1
      · simp [checkCredits,← show a = assess c b.remaining line.payment from rfl,computed,same,Except.mapError,bind,Except.bind] at run
      · simp only [checkCredits,← show a = assess c b.remaining line.payment from rfl,computed,same,if_false,Except.mapError,
          bind,Except.bind,Except.error.injEq] at run
        exact run ▸ LineFailure.wrong o ((post_exact a clock o).mp computed) same
  · intro failed
    cases failed with
    | unresolved reason computed => simp [checkCredits,computed,Except.mapError,bind,Except.bind]
    | wrong o legal diff =>
      have computed := (post_exact a clock o).mpr legal
      simp [checkCredits,← show a = assess c b.remaining line.payment from rfl,computed,diff,Except.mapError,bind,Except.bind]

theorem unresolved_has_no_outcome (failed : LineFailure c b line (.unresolved payment reason)) :
    ¬ ∃ o, Composition.Witness (family line.payment.stamp.day) (assess c b.remaining line.payment) o := by
  cases failed with
  | unresolved _ computed =>
    rintro ⟨o,w⟩
    have clock : (assess c b.remaining line.payment).knownThrough.before line.payment.stamp = false := by
      simp [assess,Moment.before]
    have success := (post_exact _ clock o).mpr w
    rw [computed] at success
    contradiction

theorem corrected_line_posts (failed : LineFailure c b line (.wrongShares reported shares)) :
    ∃ after, PostedLines c b [⟨reported.payment,shares⟩] after := by
  cases failed with
  | wrong o legal _ => exact ⟨_,.entry o legal (.nil _)⟩

theorem first_failure_exact (c : Case) (b : Book) (lines : List CreditLine) (issue : CreditIssue) :
    checkCredits c b lines = .error issue ↔
      ∃ pre line suffix mid, lines = pre ++ line :: suffix ∧ PostedLines c b pre mid ∧
        LineFailure c mid line issue := by
  constructor
  · intro failed
    induction lines generalizing b with
    | nil => contradiction
    | cons l ls ih =>
      change checkCredits c b ([l] ++ ls) = _ at failed
      rw [checkCredits_append] at failed
      cases one : checkCredits c b [l] with
      | error e =>
        rw [one] at failed
        cases failed
        exact ⟨[],l,ls,b,rfl,.nil _,(line_failure_exact l).mp one⟩
      | ok next =>
        rw [one] at failed
        obtain ⟨pre,line,postRows,mid,eq,valid,err⟩ := ih next failed
        have full : PostedLines c b ([l] ++ pre) mid := (checkCredits_exact ..).mp (by
          rw [checkCredits_append,one]; exact (checkCredits_exact ..).mpr valid)
        exact ⟨l :: pre,line,postRows,mid,congrArg (l :: ·) eq,full,err⟩
  · rintro ⟨pre,line,rest,mid,rfl,valid,failed⟩
    rw [checkCredits_append,(checkCredits_exact ..).mpr valid]
    change checkCredits c mid ([line] ++ rest) = _
    rw [checkCredits_append,(line_failure_exact line).mpr failed]
    rfl

theorem check_reconstructed (trace : Trace c b events last) (explained : CreditsExplain b last events lines) :
    checkCredits c b lines = .ok last := by
  obtain ⟨actual,posted,verified⟩ := trace_posted_credits trace
  rw [credits_unique explained verified]
  exact (checkCredits_exact ..).mpr posted

theorem reconstructed_trace_exact (explained : CreditsExplain b last events lines) :
    checkCredits c b lines = .ok last ↔ Trace c b events last := by
  constructor
  · intro run
    have posted := (checkCredits_exact ..).mp run
    rw [← explained.1]
    clear explained run
    induction posted with
    | nil => exact .nil _
    | entry o laws _ rest => exact .entry o laws rest
  · intro trace
    exact check_reconstructed trace explained

def Event.inUnits (e : Event) (k : Nat) : Event := {e with amount := k*e.amount}

def bookInUnits (b : Book) (k : Nat) : Book :=
  ⟨scaleAmounts k b.remaining,k*b.unapplied,fun side => (b.rows side).map (fun r => {r with amount := k*r.amount})⟩

private theorem advance_units (b : Book) (e : Event) (o : Ledger) (k : Nat) :
    advance (bookInUnits b k) (e.inUnits k) (scaleAmounts k o.1,fun key => k*o.2 key) =
      bookInUnits (advance b e o) k := by
  simp only [advance,bookInUnits,Event.inUnits,scaleAmounts,Nat.mul_add,List.map_cons]
  congr 1
  funext side
  cases side <;> rfl

theorem trace_in_units (trace : Trace c b events last) (k : Nat) :
    Trace {c with balances := scaleAmounts k c.balances,paid := k*c.paid}
      (bookInUnits b k) (events.map (fun e => e.inUnits k)) (bookInUnits last k) := by
  induction trace with
  | nil => exact .nil _
  | @entry b e es last o w _ tail =>
    have clock : (assess c b.remaining e).knownThrough.before e.stamp = false := by simp [assess,Moment.before]
    have refined := subdivision_preserves (assess c b.remaining e) clock w k
    apply Trace.entry (e := e.inUnits k) (b := bookInUnits b k) (c := {c with balances := scaleAmounts k c.balances,paid := k*c.paid}) (scaleAmounts k o.1,fun key => k*o.2 key) refined
    rw [advance_units]
    exact tail

private theorem book_units_compose (b : Book) (k n : Nat) :
    bookInUnits (bookInUnits b k) n = bookInUnits b (n*k) := by
  simp [bookInUnits,scaleAmounts,List.map_map,Function.comp_def,Nat.mul_assoc]

private theorem event_units_compose (e : Event) (k n : Nat) :
    (e.inUnits k).inUnits n = e.inUnits (n*k) := by
  simp [Event.inUnits,Nat.mul_assoc]

/-- Единый коэффициент для всех платежей. Индукция допускает дополнительное
уточнение уже проведённых сумм, если следующая пропорция потребует его. -/
private theorem common_units (c : Case) (events : List Event) (b : Book) (factor : Nat) :
    ∃ k, 0 < k ∧ ∃ last, Trace c (bookInUnits b k) (events.map (fun e => e.inUnits (k*factor))) last := by
  induction events generalizing b factor with
  | nil => exact ⟨1,by decide,_,.nil _⟩
  | cons e es ih =>
    let head := e.inUnits factor
    let a := assess c b.remaining head
    obtain ⟨k,positive,o,law⟩ := exists_subdivision a (by simp [a,head,assess,Moment.before])
    let fromBook := bookInUnits b k
    let payment := head.inUnits k
    have posted : Composition.Witness (family payment.stamp.day) (assess c fromBook.remaining payment) o := law
    obtain ⟨n,finer,last,rest⟩ := ih (advance fromBook payment o) (k*factor)
    have refined := subdivision_preserves (assess c fromBook.remaining payment)
      (by simp [assess,Moment.before]) posted n
    have trace : Trace c (bookInUnits fromBook n)
        (payment.inUnits n :: es.map (fun x => x.inUnits (n*(k*factor)))) last := by
      apply Trace.entry (c := c) (e := payment.inUnits n) (b := bookInUnits fromBook n)
        (scaleAmounts n o.1,fun key => n*o.2 key) refined
      rw [advance_units]
      exact rest
    refine ⟨n*k,Nat.mul_pos finer positive,last,?_⟩
    simpa only [fromBook,head,payment,book_units_compose,event_units_compose,List.map_cons,Nat.mul_assoc] using trace

theorem replay_exact (c : Case) (events : List Event) (b last : Book) :
    replay c b events = .ok last ↔ Trace c b events last := by
  induction events generalizing b with
  | nil =>
    constructor
    · intro h; cases h; exact .nil _
    · intro h; cases h; rfl
  | cons e es ih =>
    rw [step]
    let a := assess c b.remaining e
    have clock : a.knownThrough.before a.cut = false := by simp [a,assess,Moment.before]
    constructor
    · intro run
      cases h : post a with
      | error err => change (post a).bind _ = _ at run; rw [h] at run; contradiction
      | ok o =>
        apply Trace.entry o ((post_exact a clock o).mp h)
        apply (ih _).mp
        change (post a).bind _ = _ at run
        rw [h] at run
        exact run
    · intro trace
      cases trace with
      | entry o w tail =>
        have h := (post_exact a clock o).mpr w
        change (post a).bind _ = _
        rw [h]
        exact (ih _).mpr tail

theorem replay_some_units (c : Case) (events : List Event) (b : Book) :
    ∃ k, 0 < k ∧ ∃ last, replay c (bookInUnits b k) (events.map (fun e => e.inUnits k)) = .ok last := by
  obtain ⟨k,positive,last,trace⟩ := common_units c events b 1
  exact ⟨k,positive,last,(replay_exact ..).mpr (by simpa only [Nat.mul_one] using trace)⟩

theorem split_trace (xs ys : List Event) (h : Trace c b (xs ++ ys) last) :
    ∃ mid, Trace c b xs mid ∧ Trace c mid ys last := by
  induction xs generalizing b with
  | nil => exact ⟨b,.nil _,h⟩
  | cons x xs ih =>
    cases h with
    | entry o w tail =>
      obtain ⟨mid,left,right⟩ := ih tail
      exact ⟨mid,.entry o w left,right⟩

theorem replay_common_prefixes (c : Case) (events : List Event) (b : Book) :
    ∃ k, 0 < k ∧ ∃ last, ∀ pre rest, events = pre ++ rest →
      ∃ mid, Trace c (bookInUnits b k) (pre.map (fun e => e.inUnits k)) mid ∧
        Trace c mid (rest.map (fun e => e.inUnits k)) last := by
  obtain ⟨k,positive,last,run⟩ := replay_some_units c events b
  refine ⟨k,positive,last,?_⟩
  intro pre rest splitAt
  have trace := (replay_exact ..).mp run
  rw [splitAt,List.map_append] at trace
  exact split_trace _ _ trace

theorem replay_in_units (run : replay c b events = .ok last) (k : Nat) :
    replay {c with balances := scaleAmounts k c.balances,paid := k*c.paid}
      (bookInUnits b k) (events.map (fun e => e.inUnits k)) = .ok (bookInUnits last k) :=
  (replay_exact ..).mpr (trace_in_units ((replay_exact ..).mp run) k)

/-- Любое общее уточнение двух шкал даёт одну книгу, включая все строки
по обоим долгам. Исходная целочисленная книга могла не допускать проводку. -/
theorem replay_common_unit_agreement (c : Case) (b : Book) (events : List Event)
    (k n u v : Nat) (common : u*k = v*n)
    (left : replay c (bookInUnits b k) (events.map (fun e => e.inUnits k)) = .ok x)
    (right : replay c (bookInUnits b n) (events.map (fun e => e.inUnits n)) = .ok y) :
    bookInUnits x u = bookInUnits y v := by
  have refineRun (factor extra : Nat) (result : Book)
      (run : replay c (bookInUnits b factor) (events.map (fun e => e.inUnits factor)) = .ok result) :
      replay c (bookInUnits b (extra*factor)) (events.map (fun e => e.inUnits (extra*factor))) =
        .ok (bookInUnits result extra) := by
    have next := replay_in_units run extra
    change replay c _ _ = _ at next
    simpa only [book_units_compose,List.map_map,Function.comp_def,event_units_compose] using next
  have first := refineRun k u x left
  rw [common] at first
  exact Except.ok.inj (first.symm.trans (refineRun n v y right))

/-- Существует запись всей истории, с которой согласуется любая другая
точная запись после пересчёта в единицу с произведением коэффициентов. -/
theorem common_book_unique_up_to_units (c : Case) (b : Book) (events : List Event) :
    ∃ k, 0 < k ∧ ∃ x, replay c (bookInUnits b k) (events.map (fun e => e.inUnits k)) = .ok x ∧
      ∀ n y, 0 < n → replay c (bookInUnits b n) (events.map (fun e => e.inUnits n)) = .ok y →
        bookInUnits x n = bookInUnits y k := by
  obtain ⟨k,positive,x,left⟩ := replay_some_units c events b
  exact ⟨k,positive,x,left,fun n _ _ right =>
    replay_common_unit_agreement c b events k n n k (Nat.mul_comm ..) left right⟩

theorem prefix_unit_agreement (c : Case) (b : Book) (pre rest : List Event)
    (k n u v : Nat) (common : u*k = v*n)
    (left : replay c (bookInUnits b k) ((pre ++ rest).map (fun e => e.inUnits k)) = .ok x)
    (right : replay c (bookInUnits b n) ((pre ++ rest).map (fun e => e.inUnits n)) = .ok y) :
    ∃ midK midN, Trace c (bookInUnits b k) (pre.map (fun e => e.inUnits k)) midK ∧
      Trace c (bookInUnits b n) (pre.map (fun e => e.inUnits n)) midN ∧
      bookInUnits midK u = bookInUnits midN v ∧
      Trace c midK (rest.map (fun e => e.inUnits k)) x ∧ Trace c midN (rest.map (fun e => e.inUnits n)) y := by
  have splitRun (factor : Nat) (result : Book)
      (run : replay c (bookInUnits b factor) ((pre ++ rest).map (fun e => e.inUnits factor)) = .ok result) := by
    have trace := (replay_exact ..).mp run
    rw [List.map_append] at trace
    exact split_trace _ _ trace
  obtain ⟨midK,firstK,lastK⟩ := splitRun k x left
  obtain ⟨midN,firstN,lastN⟩ := splitRun n y right
  exact ⟨midK,midN,firstK,firstN,replay_common_unit_agreement c b pre k n u v common
    ((replay_exact ..).mpr firstK) ((replay_exact ..).mpr firstN),lastK,lastN⟩

theorem unique (hx : Trace c b events x) (hy : Trace c b events y) : x = y :=
  Except.ok.inj (((replay_exact ..).mpr hx).symm.trans ((replay_exact ..).mpr hy))

def visible (cut : Moment) (events : List Event) := events.filter fun e => !(cut.before e.stamp)

theorem replay_cut_in_units (cut : Moment) (events : List Event)
    (run : replay c b (visible cut events) = .ok last) (k : Nat) :
    replay {c with balances := scaleAmounts k c.balances,paid := k*c.paid}
      (bookInUnits b k) (visible cut (events.map (fun e => e.inUnits k))) = .ok (bookInUnits last k) := by
  have same : visible cut (events.map (fun e => e.inUnits k)) =
      (visible cut events).map (fun e => e.inUnits k) := by
    clear run
    induction events with
    | nil => rfl
    | cons e es ih =>
      cases seen : cut.before e.stamp <;> simp_all [visible,Event.inUnits,List.filter]
  rw [same]
  exact replay_in_units run k

private theorem mapped_visible (c : Case) (cut : Moment) (events : List Event) :
    PaymentHistoryConsistency.visibleReceipts cut (events.map (toReceipt c)) =
      (visible cut events).map (toReceipt c) := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    cases h : cut.before e.stamp <;>
      simp_all [visible,PaymentHistoryConsistency.visibleReceipts,toReceipt,List.filter]

/-- Платежи после раннего среза и до позднего среза включительно. -/
def betweenCuts (early late : Moment) (events : List Event) :=
  events.filter fun e => early.before e.stamp && !(late.before e.stamp)

private theorem mapped_between (c : Case) (early late : Moment) (events : List Event) :
    PaymentHistoryConsistency.betweenCuts early late (events.map (toReceipt c)) =
      (betweenCuts early late events).map (toReceipt c) := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    cases a : early.before e.stamp <;> cases b : late.before e.stamp <;>
      simp_all [betweenCuts,PaymentHistoryConsistency.betweenCuts,toReceipt,List.filter]

theorem replay_between (c : Case) (b : Book) (events : List Event) (start early late : Moment)
    (ordered : PaymentHistoryConsistency.orderedFrom start (events.map (toReceipt c)))
    (advances : late.before early = false) :
    replay c b (visible late events) = (replay c b (visible early events)).bind
      (fun mid => replay c mid (betweenCuts early late events)) := by
  simpa only [PaymentHistoryConsistency.replay_visible,mapped_visible,mapped_between,replay] using
    PaymentHistoryConsistency.replay_between_cuts b early late start (events.map (toReceipt c)) ordered advances

theorem trace_between (c : Case) (events : List Event) (start early late : Moment)
    (ordered : PaymentHistoryConsistency.orderedFrom start (events.map (toReceipt c)))
    (advances : late.before early = false)
    (first : Trace c b (visible early events) mid) (second : Trace c b (visible late events) last) :
    Trace c mid (betweenCuts early late events) last := by
  have transition := replay_between c b events start early late ordered advances
  rw [(replay_exact ..).mpr first,(replay_exact ..).mpr second] at transition
  exact (replay_exact ..).mp transition.symm

/-- Календарные проводки устанавливают тот же остаток, который используется
при закрытии требований к конкретным должнику и кредитору на срезе. -/
theorem history_exact [DecidableEq K] [DecidableEq P]
    (a : Assessment (PaymentHistoryConsistency.History K P) Unit) (c : Case)
    (events : List Event) (source : a.history.events = events.map (toReceipt c))
    (valid : (PaymentHistoryConsistency.model K P).admissible a) (last : Book) :
    Trace c ⟨a.history.opening,0,fun _ => []⟩ (visible a.cut events) last ↔
      Composition.Witness (PaymentHistoryConsistency.model K P) a (last,a.history.key) := by
  rw [← replay_exact]
  let start : Book := ⟨a.history.opening,0,fun _ => []⟩
  have move := PaymentHistoryConsistency.replay_continues (early := a.cut) (late := a.cut)
    (old := []) (new := a.history.events) (extra := (visible a.cut events).map (toReceipt c))
    start (by simpa only [source,List.nil_append] using mapped_visible c a.cut events)
  obtain ⟨⟨b,key⟩,w⟩ := PaymentHistoryConsistency.payment_history_realizable a valid
  have sameKey := w.1.1
  change key = a.history.key at sameKey
  subst key
  have fromWitness := fun (x : Book) (wx : Composition.Witness (PaymentHistoryConsistency.model K P)
    a (x,a.history.key)) => move.symm.trans wx.1.2.1
  constructor
  · intro run
    have same := Except.ok.inj ((fromWitness b w).symm.trans run)
    exact same ▸ w
  · exact fromWitness last

/-- Допустимость задаётся для фактических сумм и сроков на каждом шаге,
на всех последующих остатках, соответствующих правилам трёх параграфов. -/
def payable (c : Case) (b : Book) : List Event → Prop
  | [] => True
  | e :: es =>
    let a := assess c b.remaining e
    (family e.stamp.day).admissible a ∧ ∀ o, Composition.Witness (family e.stamp.day) a o →
      payable c (advance b e o) es

theorem payable_exact (c : Case) (events : List Event) (b : Book) :
    payable c b events ↔ ∃ last, Trace c b events last := by
  induction events generalizing b with
  | nil => exact ⟨fun _ => ⟨b,.nil _⟩,fun _ => trivial⟩
  | cons e es ih =>
    let a := assess c b.remaining e
    have clock : a.knownThrough.before a.cut = false := by simp [a,assess,Moment.before]
    constructor
    · rintro ⟨valid,rest⟩
      obtain ⟨o,w⟩ := jointly_realizable _ a valid
      obtain ⟨last,trace⟩ := (ih _).mp (rest o w)
      exact ⟨last,.entry o w trace⟩
    · rintro ⟨last,trace⟩
      cases trace with
      | entry o w tail =>
        refine ⟨(admissible_iff_outcome a clock).mpr ⟨o,w⟩,fun v hv => ?_⟩
        cases outcome_unique a w hv
        exact (ih _).mpr ⟨last,tail⟩

theorem conserves (trace : Trace c b events last) :
    last.remaining.total + (events.map Event.amount).foldr Nat.add 0 + b.unapplied =
      b.remaining.total + last.unapplied := by
  induction trace with
  | nil => simp
  | @entry b e es last o w _ ih =>
    obtain ⟨debt,unused⟩ := w.1.1
    have first := debt Side.first
    have second := debt Side.second
    change o.2 (.debt .first) + o.1.first = b.remaining.first at first
    change o.2 (.debt .second) + o.1.second = b.remaining.second at second
    change o.2 .unapplied + o.1.total = e.amount at unused
    simp only [advance,Amounts.total,List.map,List.foldr] at ih unused ⊢
    change last.remaining.first + last.remaining.second + (e.amount + _) + b.unapplied = _
    omega

private def contracts : Case := ⟨{},⟨10,1,by decide⟩,⟨10,2,by decide⟩,
  .securedOtherwise,.unsecured,.absent,⟨100,100⟩,0⟩
private def opening : Book := ⟨contracts.balances,0,fun _ => []⟩
private def installments : List Event := [⟨⟨11,1⟩,60,.absent⟩,⟨⟨12,1⟩,30,.absent⟩]

example : (replay contracts opening (visible ⟨12,0⟩ installments)).map (·.remaining) = .ok ⟨40,100⟩ ∧
    (replay contracts opening installments).map (·.remaining) = .ok ⟨40,70⟩ := ⟨rfl,rfl⟩

private def equalDates := {contracts with calendar := ⟨[11]⟩,firstSecurity := .unsecured}
private def sameDay : List Event := [⟨⟨12,1⟩,40,.atPayment .first⟩,⟨⟨12,2⟩,1,.absent⟩]

example : (replay equalDates opening (visible ⟨12,1⟩ sameDay)).map (·.remaining) = .ok ⟨60,100⟩ ∧
    (replay equalDates opening sameDay).map (·.remaining) = .error .fractionalUnit := ⟨rfl,rfl⟩

private def sameDayScaled (k : Nat) :=
  (replay {equalDates with balances := scaleAmounts k equalDates.balances} (bookInUnits opening k)
    (sameDay.map (fun e => e.inUnits k))).map fun last =>
      (last.remaining.first,last.remaining.second,(last.rows .first).map Delay.Entry.amount,
        (last.rows .second).map Delay.Entry.amount)

example : sameDayScaled 8 = .ok (477,795,[3,320],[5,0]) ∧
    sameDayScaled 4 = .error .fractionalUnit := ⟨rfl,rfl⟩

private def successive (k : Nat) :=
  let c := {equalDates with balances := ⟨4,2⟩}
  let events : List Event := [⟨⟨12,1⟩,1,.absent⟩,⟨⟨12,2⟩,1,.atPayment .first⟩,⟨⟨12,3⟩,1,.absent⟩]
  (replay c (bookInUnits ⟨c.balances,0,fun _ => []⟩ k) (events.map (fun e => e.inUnits k))).map fun last =>
    (last.remaining.first,last.remaining.second,(last.rows .first).map Delay.Entry.amount,
      (last.rows .second).map Delay.Entry.amount)

example : successive 3 = .error .fractionalUnit ∧ successive 12 = .ok (21,15,[7,12,8],[5,0,4]) :=
  ⟨rfl,rfl⟩

example : successive 24 = .ok (42,30,[14,24,16],[10,0,8]) ∧
    successive 36 = .ok (63,45,[21,36,24],[15,0,12]) := ⟨rfl,rfl⟩

end Obligations.Audit.CalendarPaymentHistory
