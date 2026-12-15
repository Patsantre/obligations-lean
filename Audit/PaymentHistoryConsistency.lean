import Obligations.DelayMoney
import Audit.DatedObservations
import Audit.DefaultInterestConsistency
import Audit.PaymentDirectionConsistency
import Audit.WireConsistency
import Audit.ScheduleBalance

namespace Obligations.Audit.PaymentHistoryConsistency
open PaymentAllocation Consistency
open Surety (Moment)

structure Receipt where
  stamp : Moment
  order : Order
  amount : Nat

private def component (x : Amounts) : Side → Nat
  | .first => x.first
  | .second => x.second

structure Account where
  remaining : Amounts
  unapplied : Nat
  rows : Side → List Delay.Entry

private def initial (b : Amounts) : Account := ⟨b,0,fun _ => []⟩

private def post (a : Account) (r : Receipt) : Except Unresolved Account := do
  let d ← r.order.credit a.remaining r.amount
  return ⟨⟨a.remaining.first - d.shares.first,a.remaining.second - d.shares.second⟩,
    a.unapplied + d.unapplied,fun k => ⟨r.stamp,component d.shares k⟩ :: a.rows k⟩

private def replay (cut : Moment) : Account → List Receipt → Except Unresolved Account
  | a,[] => .ok a
  | a,r :: rs => do
    let next ← if cut.before r.stamp then pure a else post a r
    replay cut next rs

private def posted (cut : Moment) (xs : List Delay.Entry) (start : Nat := 0) :=
  xs.foldl (fun n x => if Delay.Side.atEvent.reached cut x.when then n + x.amount else n) start

private theorem posted_shift (cut : Moment) (xs : List Delay.Entry) (start : Nat) :
    posted cut xs start = start + posted cut xs := by
  induction xs generalizing start with
  | nil => simp [posted]
  | cons x xs ih =>
    unfold posted
    simp only [List.foldl_cons]
    cases active : Delay.Side.atEvent.reached cut x.when <;> simp only [active,if_true,if_false,Nat.zero_add]
    · exact ih start
    · exact (ih _).trans (by rw [Nat.add_assoc,← ih]; rfl)

private def conserved (before : Amounts) (a : Account) (cut : Moment) :=
  ∀ k, component a.remaining k + posted cut (a.rows k) = component before k

private theorem post_conserves {a next : Account} (r : Receipt) (cut : Moment) (before : Amounts)
    (valid : conserved before a cut) (seen : cut.before r.stamp = false) (run : post a r = .ok next) :
    conserved before next cut ∧ next.remaining.total + r.amount + a.unapplied =
      a.remaining.total + next.unapplied := by
  cases h : r.order.credit a.remaining r.amount with
  | error e => simp [post,h,bind,Except.bind] at run
  | ok d =>
    simp [post,h,pure,Except.pure,bind,Except.bind] at run
    subst next
    have one := d.withinFirst
    have two := d.withinSecond
    have allPaid := d.accountedFor
    constructor
    · intro k
      have prior := valid k
      change component _ k + posted cut (⟨r.stamp,component d.shares k⟩ :: a.rows k) = _
      have splitRows : posted cut (⟨r.stamp,component d.shares k⟩ :: a.rows k) =
          component d.shares k + posted cut (a.rows k) := by
        unfold posted
        simp only [List.foldl_cons,Delay.Side.reached,seen,Bool.not_false,if_true,Nat.zero_add]
        exact posted_shift cut _ _
      rw [splitRows]
      cases k <;> simp only [component] at * <;> omega
    · simp [Amounts.total] at * <;> omega

private def received (cut : Moment) : List Receipt → Nat
  | [] => 0
  | r :: rs => (if cut.before r.stamp then 0 else r.amount) + received cut rs

theorem replay_conserves (rs : List Receipt) (before : Amounts) (cut : Moment) (a last : Account)
    (valid : conserved before a cut) (run : replay cut a rs = .ok last) :
    conserved before last cut ∧ last.remaining.total + received cut rs + a.unapplied =
      a.remaining.total + last.unapplied := by
  induction rs generalizing a with
  | nil =>
    cases run
    exact ⟨valid,by simp [received]⟩
  | cons r rs ih =>
    cases seen : cut.before r.stamp with
    | true =>
      simp [replay,seen,bind,Except.bind,pure,Except.pure] at run
      simpa [received,seen] using ih a valid run
    | false =>
      cases h : post a r with
      | error e => simp [replay,seen,h,bind,Except.bind] at run
      | ok next =>
        simp [replay,seen,h,bind,Except.bind] at run
        obtain ⟨step,balance⟩ := post_conserves r cut before valid seen h
        obtain ⟨final,tail⟩ := ih next step run
        exact ⟨final,by simp only [received,seen,if_false,Bool.false_eq_true]; omega⟩

private def schedule (key : Discharge.Target K P) (episode : K) (opens cut : Moment)
    (units : Nat) (rows : List Delay.Entry) : Delay.Schedule K P :=
  ⟨⟨key.contract,key.duty,episode,key.debtor,key.creditor,opens⟩,opens,units,[],rows,cut⟩

private def debtBook (key : Discharge.Target K P) (episode : K) (opens cut : Moment)
    (units : Nat) (rows : List Delay.Entry) : Discharge.Book K P :=
  {duties := [⟨{schedule := schedule key episode opens cut units rows},true⟩]}

private theorem book_balance_through [DecidableEq K] [DecidableEq P] (key : Discharge.Target K P) (episode : K)
    (opens cut seen horizon : Moment) (units : Nat) (rows : List Delay.Entry)
    (opened : cut.before opens = false) (clock : seen.before cut = false) (complete : horizon.before cut = false) :
    (debtBook key episode opens horizon units rows).remaining key cut seen = .ok (units - posted cut rows) := by
  let s := schedule key episode opens horizon units rows
  rw [show (debtBook key episode opens horizon units rows).remaining key cut seen =
    (ScheduleBalance.book s true).remaining (Discharge.Target.ofRef s.ref) cut seen by rfl,
    ScheduleBalance.remaining s true cut seen clock complete]
  simp [s,schedule,Delay.Schedule.portions,Delay.Side.reached,opened]
  change max (min units (posted cut rows)) units - min units (posted cut rows) = _
  omega

private theorem book_balance [DecidableEq K] [DecidableEq P] (key : Discharge.Target K P) (episode : K)
    (opens cut seen : Moment) (units : Nat) (rows : List Delay.Entry)
    (opened : cut.before opens = false) (clock : seen.before cut = false) :
    (debtBook key episode opens cut units rows).remaining key cut seen = .ok (units - posted cut rows) :=
  book_balance_through key episode opens cut seen cut units rows opened clock (by simp [Moment.before])

private def representable (cut : Moment) : Account → List Receipt → Prop
  | _,[] => True
  | a,r :: rs =>
    if cut.before r.stamp then representable cut a rs else
    PaymentConsistency.History.feasible ⟨a.remaining,
      min r.amount (PaymentDischargeConsistency.room r.order a.remaining),r.order⟩ ∧
    ∀ next, post a r = .ok next → representable cut next rs

private theorem replay_exists (cut : Moment) (rs : List Receipt) (a : Account)
    (ok : representable cut a rs) : ∃ out, replay cut a rs = .ok out := by
  induction rs generalizing a with
  | nil => exact ⟨_,rfl⟩
  | cons r rs ih =>
    cases seen : cut.before r.stamp <;> simp [representable,seen] at ok
    · obtain ⟨d,h,_⟩ := PaymentDischargeConsistency.credit_exists _ _ _ ok.1
      have step : ∃ next, post a r = .ok next := by
        simp [post,h,bind,Except.bind,pure,Except.pure]
      obtain ⟨next,record⟩ := step
      simpa [replay,seen,record,bind,Except.bind] using ih next (ok.2 next record)
    · simpa [replay,seen,pure,Except.pure,bind,Except.bind] using ih a ok

/-- Полученные к срезу платежи сохраняют порядок входа и кратность. -/
def visibleReceipts (cut : Moment) (rs : List Receipt) := rs.filter fun r => !(cut.before r.stamp)

/-- Последовательно зачисляет уже отобранные поступления в существующую книгу. -/
def postReceipts (a : Account) : List Receipt → Except Unresolved Account
  | [] => .ok a
  | r :: rs => do postReceipts (← post a r) rs

theorem replay_visible (cut : Moment) (a : Account) (rs : List Receipt) :
    replay cut a rs = postReceipts a (visibleReceipts cut rs) := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    cases seen : cut.before r.stamp with
    | true => simpa [visibleReceipts,List.filter,replay,seen,bind,Except.bind,pure,Except.pure] using ih a
    | false =>
      cases h : post a r with
      | error e => simp [visibleReceipts,List.filter,replay,postReceipts,seen,h,bind,Except.bind]
      | ok next => simpa [visibleReceipts,List.filter,replay,postReceipts,seen,h,bind,Except.bind] using ih next

private theorem postReceipts_append (a : Account) (prior suffix : List Receipt) :
    postReceipts a (prior ++ suffix) = (postReceipts a prior).bind (fun mid => postReceipts mid suffix) := by
  induction prior generalizing a with
  | nil => rfl
  | cons r rs ih =>
    cases h : post a r <;> simp [List.cons_append,postReceipts,h,bind,Except.bind,ih]

/-- Расчёт нового среза продолжает предыдущий с первой новой видимой записи.
Равенство охватывает как результат, так и ошибки распределения. -/
theorem replay_continues {early late : Moment} {old new extra : List Receipt} (a : Account)
    (extendsVisible : visibleReceipts late new = visibleReceipts early old ++ extra) :
    replay late a new = (replay early a old).bind (fun mid => postReceipts mid extra) := by
  rw [replay_visible,replay_visible,extendsVisible,postReceipts_append]

def orderedFrom (earliest : Moment) : List Receipt → Prop
  | [] => True
  | r :: rs => r.stamp.before earliest = false ∧ orderedFrom r.stamp rs

private theorem before_of_before_le (a b c : Moment) (lt : a.before b = true)
    (le : c.before b = false) : a.before c = true := by
  simp [Moment.before] at *
  omega

private theorem after_open (cut start : Moment) (rs : List Receipt) (afterStart : cut.before start = true)
    (ordered : orderedFrom start rs) : ∀ r ∈ rs, cut.before r.stamp = true := by
  induction rs generalizing start with
  | nil => simp
  | cons r rs ih =>
    have future := before_of_before_le cut start r.stamp afterStart ordered.1
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · exact future
    · exact ih r.stamp future ordered.2 x mem

def betweenCuts (early late : Moment) (rs : List Receipt) :=
  rs.filter fun r => early.before r.stamp && !(late.before r.stamp)

private theorem all_future (early late : Moment) (rs : List Receipt)
    (future : ∀ r ∈ rs, early.before r.stamp = true) :
    visibleReceipts early rs = [] ∧ betweenCuts early late rs = visibleReceipts late rs := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨_,_⟩ := ih (fun x hx => future x (.tail _ hx))
    have head := future r (.head _)
    cases h : late.before r.stamp <;>
      simp_all [betweenCuts,visibleReceipts,List.filter]

theorem visible_split (early late start : Moment) (rs : List Receipt) (ordered : orderedFrom start rs)
    (advances : late.before early = false) :
    visibleReceipts late rs = visibleReceipts early rs ++ betweenCuts early late rs := by
  induction rs generalizing start with
  | nil => rfl
  | cons r rs ih =>
    cases past : early.before r.stamp with
    | false =>
      have now : late.before r.stamp = false := by
        cases h : late.before r.stamp
        · rfl
        · have bad := before_of_before_le _ _ _ h past
          simp [advances] at bad
      simpa [visibleReceipts,betweenCuts,List.filter,past,now] using
        congrArg (r :: ·) (ih r.stamp ordered.2)
    | true =>
      apply Eq.symm
      have future : ∀ x ∈ r :: rs, early.before x.stamp = true := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | tail
        · exact past
        · exact after_open _ _ _ past ordered.2 x tail
      obtain ⟨none,all⟩ := all_future early late (r::rs) future
      rw [none,all,List.nil_append]

theorem replay_between_cuts (a : Account) (early late start : Moment) (rs : List Receipt)
    (ordered : orderedFrom start rs) (advances : late.before early = false) :
    replay late a rs = (replay early a rs).bind (fun mid => postReceipts mid (betweenCuts early late rs)) :=
  replay_continues a (visible_split _ _ _ _ ordered advances)

private theorem representable_future (early : Moment) (rs : List Receipt) (a : Account)
    (future : ∀ r ∈ rs, early.before r.stamp = true) : representable early a rs := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    simpa [representable,future r (.head _)] using ih (fun x hx => future x (.tail _ hx))

private theorem representable_earlier (early late start : Moment) (rs : List Receipt) (a : Account)
    (ord : orderedFrom start rs) (advance : late.before early = false) (fit : representable late a rs) :
    representable early a rs := by
  induction rs generalizing a start with
  | nil => trivial
  | cons r rs ih =>
    cases h : early.before r.stamp with
    | true =>
      simp only [representable,h,if_true]
      exact representable_future _ _ _ (after_open _ _ _ h ord.2)
    | false =>
      have now : late.before r.stamp = false := by
        cases hh : late.before r.stamp
        · rfl
        · have bad := before_of_before_le _ _ _ hh h
          simp [advance] at bad
      simp only [representable,now,Bool.false_eq_true,if_false] at fit
      simp only [representable,h,Bool.false_eq_true,if_false]
      exact ⟨fit.1,fun next ran => ih _ next ord.2 (fit.2 next ran)⟩

private theorem directed_feasible (r : Receipt) (a : Account) (h : r.order ≠ .proportional) :
    PaymentConsistency.History.feasible ⟨a.remaining,
      min r.amount (PaymentDischargeConsistency.room r.order a.remaining),r.order⟩ := by
  cases ord : r.order with
  | proportional => exact (h ord).elim
  | only side => cases side <;>
      simp [PaymentConsistency.History.feasible,PaymentDischargeConsistency.room,Amounts.total] <;> omega
  | firstThen side =>
      simp [PaymentConsistency.History.feasible,PaymentDischargeConsistency.room]
      exact Nat.min_le_right ..

theorem directed_representable (cut : Moment) (events : List Receipt) (a : Account)
    (orders : ∀ r ∈ events, r.order ≠ .proportional) : representable cut a events := by
  induction events generalizing a with
  | nil => trivial
  | cons r rs ih =>
    have tail := fun next => ih next (fun x mem => orders x (List.mem_cons_of_mem _ mem))
    cases seen : cut.before r.stamp <;> simp only [representable,seen,Bool.false_eq_true,if_false,if_true]
    · exact ⟨directed_feasible _ _ (orders _ (.head _)),fun next _ => tail next⟩
    · exact tail a

structure History (K P : Type) where
  opening : Amounts
  events : List Receipt
  key : Side → Discharge.Target K P
  episode : K
  opens : Moment

inductive Finding (P : Type) where
  | amount (n : Nat)
  | claim (v : Option (Obligation P Nat))

inductive Rule where | allocation | discharge | creditor

def model (K P : Type) [DecidableEq K] [DecidableEq P] :
    Model (History K P) Unit Rule Side (Finding P) (Account × (Side → Discharge.Target K P)) where
  admissible a := a.history.key .first ≠ a.history.key .second ∧
    (a.history.key .first).debtor = (a.history.key .second).debtor ∧
    (a.history.key .first).creditor = (a.history.key .second).creditor ∧
    orderedFrom a.history.opens a.history.events ∧
    a.knownThrough.before a.cut = false ∧ a.cut.before a.history.opens = false ∧
    representable a.cut (initial a.history.opening) a.history.events
  possible a out := out.2 = a.history.key ∧
    let o := out.1
    replay a.cut (initial a.history.opening) a.history.events = .ok o ∧
    conserved a.history.opening o a.cut ∧
    o.remaining.total + received a.cut a.history.events = a.history.opening.total + o.unapplied
  derives a rule side f := ∃ o, replay a.cut (initial a.history.opening) a.history.events = .ok o ∧
    let h := a.history
    let k := h.key side
    let units := component h.opening side
    let rows := o.rows side
    match rule,f with
    | .allocation,.amount n => n = component o.remaining side
    | .discharge,.amount n =>
      (debtBook k h.episode h.opens a.cut units rows).remaining k a.cut a.knownThrough = .ok n
    | .creditor,.claim v => ∃ within : posted a.cut rows ≤ units,
      v = Money.remainingClaim ⟨k.debtor,k.creditor,.perform units⟩ id ⟨units,posted a.cut rows⟩ rfl (.credited within)
    | _,_ => False
  satisfies out side f := match f with
    | .amount n => n = component out.1.remaining side
    | .claim v => v = Money.paymentDuty (out.2 side).debtor (out.2 side).creditor id
        (component out.1.remaining side)
  gap _ _ := False

theorem payment_history_realizable [DecidableEq K] [DecidableEq P] : JointlyRealizable (model K P) := by
  intro a ⟨_,_,_,_,clock,opened,fit⟩
  obtain ⟨out,run⟩ := replay_exists _ _ _ fit
  have start : conserved a.history.opening (initial a.history.opening) a.cut := fun _ => by
    simp [initial,posted]
  obtain ⟨balanced,total⟩ := replay_conserves _ _ _ _ _ start run
  refine ⟨(out,a.history.key),⟨rfl,run,balanced,by simpa [initial] using total⟩,?_⟩
  intro rule side f ⟨other,test,law⟩
  cases Except.ok.inj (test.symm.trans run)
  have part := balanced side
  have diff : component a.history.opening side - posted a.cut (out.rows side) =
      component out.remaining side := by omega
  cases rule <;> cases f <;> try contradiction
  · exact law
  · rename_i n
    have read := book_balance (a.history.key side) a.history.episode a.history.opens a.cut a.knownThrough
      (component a.history.opening side) (out.rows side) opened clock
    exact (Except.ok.inj (law.symm.trans read)).trans diff
  · obtain ⟨_,rfl⟩ := law
    change Money.paymentDuty _ _ id (component a.history.opening side - posted a.cut (out.rows side)) = _
    rw [diff]

private def paymentAt (cut seen : Moment) (a : Account) (r : Receipt) :
    Assessment PaymentConsistency.History Unit := ⟨⟨a.remaining,r.amount,r.order⟩,cut,seen,()⟩

/-- На каждом видимом поступлении доли, остатки и незачисленная сумма общего
исхода совпадают с проводкой, из которой начинается следующая операция. -/
inductive PaymentTrace (cut seen : Moment) : Account → List Receipt → Account → Prop
  | nil (a) : PaymentTrace cut seen a [] a
  | future {a r rs last} (later : cut.before r.stamp = true) (tail : PaymentTrace cut seen a rs last) :
      PaymentTrace cut seen a (r :: rs) last
  | entry {a r rs next last} (visible : cut.before r.stamp = false)
      (shares : Amounts) (out : PaymentDischargeConsistency.Account → Nat)
      (laws : Composition.Witness PaymentDischargeConsistency.combined (paymentAt cut seen a r) (shares,out))
      (balances : ∀ side, out (.debt side) = component next.remaining side)
      (unapplied : next.unapplied = a.unapplied + out .unapplied)
      (rows : ∀ side, next.rows side = ⟨r.stamp,component shares side⟩ :: a.rows side)
      (tail : PaymentTrace cut seen next rs last) : PaymentTrace cut seen a (r :: rs) last

private theorem same_account {a b : Account}
    (balances : ∀ side, component a.remaining side = component b.remaining side)
    (excess : a.unapplied = b.unapplied) (entries : ∀ side, a.rows side = b.rows side) : a = b := by
  obtain ⟨⟨a₁,a₂⟩,ua,ra⟩ := a
  obtain ⟨⟨b₁,b₂⟩,ub,rb⟩ := b
  cases (show a₁ = b₁ from balances .first)
  cases (show a₂ = b₂ from balances .second)
  cases (show ua = ub from excess)
  cases (show ra = rb from funext entries)
  rfl

theorem PaymentTrace.unique {cut seen a rs x y} (one : PaymentTrace cut seen a rs x)
    (two : PaymentTrace cut seen a rs y) : x = y := by
  induction one generalizing y with
  | nil => cases two; rfl
  | future later _ ih =>
    cases two with
    | future _ tail => exact ih tail
    | entry visible => simp [later] at visible
  | entry visible shares out w balances excess entries _ ih =>
    cases two with
    | future later _ => simp [later] at visible
    | entry _ shares' out' w' balances' excess' entries' tail =>
      have eq := PaymentDischargeConsistency.combined_outcome_unique _ w.1 w'.1
      cases eq
      have states := same_account (fun s => (balances s).symm.trans (balances' s))
        (excess.trans excess'.symm) (fun s => (entries s).trans (entries' s).symm)
      cases states
      exact ih tail

/-- Свидетельства распределения всех видимых платежей достаточны для
проверки представимости долей по ходу одного журнала. -/
theorem PaymentTrace.representable_inputs {cut seen a rs last}
    (clock : seen.before cut = false) (trace : PaymentTrace cut seen a rs last) :
    representable cut a rs := by
  induction trace with
  | nil => trivial
  | future later _ ih => simpa [representable,later] using ih
  | @entry a r rs next last visible shares out w balances excess entries _ ih =>
    simp only [representable,visible,Bool.false_eq_true,if_false]
    have fit : PaymentDischargeConsistency.settlement.admissible (paymentAt cut seen a r) :=
      ⟨clock,PaymentDirectionConsistency.feasible_of_allows w.1.1⟩
    refine ⟨fit.2,?_⟩
    obtain ⟨d,h,_,_⟩ := PaymentDischargeConsistency.credit_exists _ _ _ fit.2
    have eq := PaymentDischargeConsistency.combined_outcome_unique _ w.1
      (PaymentDischargeConsistency.posted_witness _ fit d h).1
    cases eq
    intro b step
    change r.order.credit a.remaining r.amount = .ok d at h
    simp only [post,h,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at step
    subst b
    suffices next = ⟨⟨a.remaining.first - d.shares.first,
        a.remaining.second - d.shares.second⟩, a.unapplied + d.unapplied,
        fun s => ⟨r.stamp,component d.shares s⟩ :: a.rows s⟩ by
      rw [← this]
      exact ih
    exact same_account (fun s => by cases s <;> exact (balances _).symm) excess entries

private theorem traced_replay (cut seen : Moment) (clock : seen.before cut = false)
    (rs : List Receipt) (a last : Account) (valid : representable cut a rs)
    (run : replay cut a rs = .ok last) : PaymentTrace cut seen a rs last := by
  induction rs generalizing a with
  | nil => cases run; exact .nil _
  | cons r rs ih =>
    cases later : cut.before r.stamp with
    | true =>
      apply PaymentTrace.future later
      exact ih a (by simpa [representable,later] using valid)
        (by simpa [replay,later,pure,Except.pure,bind,Except.bind] using run)
    | false =>
      simp only [representable,later,Bool.false_eq_true,if_false] at valid
      obtain ⟨d,credit,unused,allowed⟩ := PaymentDischargeConsistency.credit_exists _ _ _ valid.1
      let next : Account := ⟨⟨a.remaining.first-d.shares.first,a.remaining.second-d.shares.second⟩,
        a.unapplied+d.unapplied,fun k => ⟨r.stamp,component d.shares k⟩ :: a.rows k⟩
      have step : post a r = .ok next := by simp [post,credit,next,bind,Except.bind,pure,Except.pure]
      obtain ⟨⟨shares,out⟩,w,link⟩ := PaymentDischargeConsistency.combined_covers_payment
        (paymentAt cut seen a r) ⟨clock,valid.1⟩
      have h := r.order.shares_unique _ _ _ _ allowed w.1.1
      change d.shares = shares at h
      subst shares
      refine PaymentTrace.entry (next := next) later d.shares out w ?_ ?_ (fun _ => rfl) (ih next (valid.2 next step) ?_)
      · intro side
        have eq := link.1 side
        cases side <;> change _ + _ = _ at eq
        · change out _ + d.shares.first = a.remaining.first at eq
          change out _ = a.remaining.first - d.shares.first
          omega
        · change out _ + d.shares.second = a.remaining.second at eq
          change out _ = a.remaining.second - d.shares.second
          omega
      · have rest := link.2
        change out .unapplied + d.shares.total = r.amount at rest
        have sum := d.accountedFor
        change a.unapplied + d.unapplied = a.unapplied + out .unapplied
        omega
      · simpa [replay,later,step,bind,Except.bind] using run

theorem payment_history_with_all_receipts [DecidableEq K] [DecidableEq P]
    (a : Assessment (History K P) Unit) (valid : (model K P).admissible a) :
    ∃ o, Composition.Witness (model K P) a o ∧
      PaymentTrace a.cut a.knownThrough (initial a.history.opening) a.history.events o.1 := by
  obtain ⟨o,possible,laws⟩ := payment_history_realizable a valid
  exact ⟨o,⟨possible,laws⟩,traced_replay _ _ valid.2.2.2.2.1 _ _ _ valid.2.2.2.2.2.2 possible.2.1⟩

/-- Изменение записей вне среза сохраняет тот же исход и все выводы
трёх правил по обоим долгам. Остальные факты, срез и трактовка фиксированы. -/
theorem same_visible_witness [DecidableEq K] [DecidableEq P]
    (a : Assessment (History K P) Unit) (events : List Receipt)
    (same : visibleReceipts a.cut events = visibleReceipts a.cut a.history.events)
    (o) (w : Composition.Witness (model K P) a o) :
    let b := {a with history := {a.history with events}}
    Composition.Witness (model K P) b o ∧
      ∀ n c f, (model K P).derives b n c f ↔ (model K P).derives a n c f := by
  dsimp only
  have runs : replay a.cut (initial a.history.opening) events =
      replay a.cut (initial a.history.opening) a.history.events := by
    rw [replay_visible,replay_visible,same]
  have sums (rs : List Receipt) : received a.cut rs =
      ((visibleReceipts a.cut rs).map Receipt.amount).foldr Nat.add 0 := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      cases seen : a.cut.before r.stamp <;> simp [received,visibleReceipts,List.filter,seen,ih,List.foldr]
  have money := (sums events).trans (same.symm ▸ (sums a.history.events).symm)
  have laws (n c f) : (model K P).derives {a with history := {a.history with events}} n c f ↔
      (model K P).derives a n c f := by simp only [model,runs]
  refine ⟨⟨⟨w.1.1,runs.trans w.1.2.1,w.1.2.2.1,?_⟩,fun n c f d => w.2 n c f ((laws n c f).mp d)⟩,laws⟩
  change o.1.remaining.total + received a.cut events = _
  rw [money]
  exact w.1.2.2.2

/-- Любой предшествующий срез после открытия допустимой истории имеет общий
исход. Продолжение проводки из него воспроизводит весь поздний исход. -/
theorem witnesses_between_cuts [DecidableEq K] [DecidableEq P]
    (a : Assessment (History K P) Unit) (valid : (model K P).admissible a)
    (early : Moment) (opened : early.before a.history.opens = false) (advance : a.cut.before early = false) :
    let b := {a with cut := early}
    ∃ x y, Composition.Witness (model K P) b x ∧ Composition.Witness (model K P) a y ∧
      x.2 = y.2 ∧ postReceipts x.1 (betweenCuts early a.cut a.history.events) = .ok y.1 := by
  obtain ⟨y,wy⟩ := payment_history_realizable a valid
  obtain ⟨keys,debtors,creditors,ordered,clock,_,fit⟩ := valid
  have earlyClock : a.knownThrough.before early = false := by
    cases h : a.knownThrough.before early
    · rfl
    · have bad := before_of_before_le _ _ _ h advance
      simp [clock] at bad
  let b := {a with cut := early}
  have beforeValid : (model K P).admissible b :=
    ⟨keys,debtors,creditors,ordered,earlyClock,opened,representable_earlier _ _ _ _ _ ordered advance fit⟩
  obtain ⟨x,wx⟩ := payment_history_realizable b beforeValid
  have incremental := replay_between_cuts (initial a.history.opening) early a.cut _ _ ordered advance
  have first : replay early (initial a.history.opening) a.history.events = .ok x.1 := wx.1.2.1
  rw [first,wy.1.2.1] at incremental
  exact ⟨x,y,wx,wy,wx.1.1.trans wy.1.1.symm,incremental.symm⟩

theorem history_outcome_unique [DecidableEq K] [DecidableEq P]
    {a : Assessment (History K P) Unit} {x y} (hx : (model K P).possible a x)
    (hy : (model K P).possible a y) : x = y := by
  exact Prod.ext (Except.ok.inj (hx.2.1.symm.trans hy.2.1)) (hx.1.trans hy.1.symm)

/-- Единое семейство книг на всём интервале от открытия до горизонта проверки. -/
theorem history_across_cuts [DecidableEq K] [DecidableEq P]
    (a : Assessment (History K P) Unit) (valid : (model K P).admissible a) :
    let Cuts := {t : Moment // t.before a.history.opens = false ∧ a.cut.before t = false}
    ∃ books : Cuts → Account × (Side → Discharge.Target K P),
      (∀ t, Composition.Witness (model K P) {a with cut := t.val} (books t)) ∧
      ∀ early late, late.val.before early.val = false →
        postReceipts (books early).1 (betweenCuts early.val late.val a.history.events) = .ok (books late).1 := by
  let Cuts := {t : Moment // t.before a.history.opens = false ∧ a.cut.before t = false}
  have existsAt (t : Cuts) :
      ∃ o, Composition.Witness (model K P) {a with cut := t.val} o := by
    obtain ⟨x,_,wx,_⟩ := witnesses_between_cuts a valid t.val t.property.1 t.property.2
    exact ⟨x,wx⟩
  let books (t : Cuts) := Classical.choose (existsAt t)
  have laws (t : Cuts) := Classical.choose_spec (existsAt t)
  refine ⟨books,laws,?_⟩
  intro early late advance
  have timeline := replay_between_cuts (initial a.history.opening) early.val late.val _ _
    valid.2.2.2.1 advance
  have run (t : Cuts) : replay t.val (initial a.history.opening) a.history.events = .ok (books t).1 :=
    (laws t).1.2.1
  rw [run early,run late] at timeline
  exact timeline.symm

private def withinDay : List Receipt :=
  [⟨⟨1,0⟩,.only .first,1⟩,⟨⟨1,1⟩,.proportional,1⟩,⟨⟨1,2⟩,.only .second,1⟩]

/-- После первой проводки остаётся по одной единице на долг. Во второй момент
платёж в одну единицу невозможно распределить поровну в единицах книги. -/
theorem later_fractional_payment :
    (replay ⟨1,0⟩ (initial ⟨2,1⟩) withinDay).map Account.remaining = .ok ⟨1,1⟩ ∧
    replay ⟨1,1⟩ (initial ⟨2,1⟩) withinDay = .error .fractionalUnit ∧
    replay ⟨1,2⟩ (initial ⟨2,1⟩) withinDay = .error .fractionalUnit ∧
    betweenCuts ⟨1,0⟩ ⟨1,1⟩ withinDay = [⟨⟨1,1⟩,.proportional,1⟩] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def datedExample : History Nat Nat :=
  ⟨⟨5,7⟩,[⟨⟨1,0⟩,.only .first,8⟩,⟨⟨2,0⟩,.firstThen .first,2⟩,⟨⟨3,0⟩,.only .second,6⟩],
    (fun s => ⟨0,match s with | .first => 1 | .second => 2,3,4⟩),0,⟨0,0⟩⟩

private def fractionalAt (slot : Nat) : Assessment (History Nat Nat) Unit :=
  ⟨{datedExample with opening := ⟨2,1⟩,events := withinDay},⟨1,slot⟩,⟨1,2⟩,()⟩

theorem admissibility_can_end_within_day :
    (model Nat Nat).admissible (fractionalAt 0) ∧ ¬ (model Nat Nat).admissible (fractionalAt 1) := by
  constructor
  · refine ⟨by decide,rfl,rfl,⟨rfl,rfl,rfl,trivial⟩,rfl,rfl,?_⟩
    change representable ⟨1,0⟩ (initial ⟨2,1⟩) withinDay
    simp only [withinDay,representable]
    exact ⟨⟨by decide,by decide⟩,fun _ _ => trivial⟩
  · intro valid
    obtain ⟨o,w⟩ := payment_history_realizable (fractionalAt 1) valid
    have ran : replay ⟨1,1⟩ (initial ⟨2,1⟩) withinDay = .ok o.1 := w.1.2.1
    rw [later_fractional_payment.2.1] at ran
    contradiction

theorem dated_trace_example :
    let a : Assessment (History Nat Nat) Unit := ⟨datedExample,⟨3,0⟩,⟨3,0⟩,()⟩
    ∃ o, Composition.Witness (model Nat Nat) a o ∧
      PaymentTrace a.cut a.knownThrough (initial a.history.opening) a.history.events o.1 ∧
      o.1.remaining = ⟨0,0⟩ ∧ o.1.unapplied = 4 := by
  dsimp only
  let a : Assessment (History Nat Nat) Unit := ⟨datedExample,⟨3,0⟩,⟨3,0⟩,()⟩
  have fit : (model Nat Nat).admissible a := by
    refine ⟨by decide,rfl,rfl,?_,rfl,rfl,directed_representable _ _ _ ?_⟩
    · exact ⟨rfl,rfl,rfl,trivial⟩
    · intro r hr
      simp only [a,datedExample,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide
  obtain ⟨o,w,trace⟩ := payment_history_with_all_receipts a fit
  refine ⟨o,w,trace,?_⟩
  have read := w.1.2.1
  let totals := fun (x : Account) => (x.remaining,x.unapplied)
  have computed : (replay a.cut (initial a.history.opening) a.history.events).map totals =
      .ok (⟨0,0⟩,4) := by rfl
  rw [read] at computed
  exact ⟨congrArg Prod.fst (Except.ok.inj computed),congrArg Prod.snd (Except.ok.inj computed)⟩

private def observe (day : Nat) := do
  let h := datedExample
  let cut : Moment := ⟨day,0⟩
  let a ← (replay cut (initial h.opening) h.events).mapError Sum.inl
  let balance := fun s => ((debtBook (h.key s) h.episode h.opens cut (component h.opening s)
    (a.rows s)).remaining (h.key s) cut cut).mapError Sum.inr
  return (← balance .first,← balance .second,a.unapplied)

example : observe 1 = .ok (0,7,3) ∧ observe 2 = .ok (0,5,3) ∧ observe 3 = .ok (0,0,4) := ⟨rfl,rfl,rfl⟩

section BankTransfer
open WireConsistency BankPayment DesignatedPayment PaymentComponents
variable {K P I B L : Type} {sales : Sales K P I} [DecidableEq K] [DecidableEq P] [DecidableEq B]

def priceKey (sales : Sales K P I) (side : Side) (duty : K) : Discharge.Target K P :=
  ⟨(sales.contract side).id,duty,sales.buyer,sales.seller⟩

/-- Платёж с назначением. Книга исполнения получает только часть перевода,
зачтённую в цену. Срез банковской модели задан с точностью до дня. -/
def wirePriceBook (h : WireConsistency.History sales B L) (reading : Reading) (side : Side)
    (duty episode : K) (opens cut : Moment) : Option (Discharge.Book K P) := do
  let day ← legalDay h.wire reading
  let debt := h.opening.debt side
  let result := debt.settle h.amount (h.opening.charges side).priority
  let rows := if side = h.side then day.toList.map (fun d =>
    (⟨⟨d,0⟩,debt.principal - result.remaining.principal⟩ : Delay.Entry)) else []
  return debtBook (priceKey sales side duty) episode opens cut debt.principal rows

theorem wire_books_agree (h : WireConsistency.History sales B L) (reading : Reading)
    (duty episode : K) (opens cut seen : Moment) (opened : cut.before opens = false)
    (clock : seen.before cut = false) (known : (legalDay h.wire reading).isSome = true) :
    ∃ closing untouched selectedBook otherBook,
      (h.wire.accountsAsOf h.opening (sales.contract h.side).id h.amount cut.day).map
        (fun a => (a.debt h.side,a.debt (other h.side))) = .ok (closing,untouched) ∧
      wirePriceBook h reading h.side duty episode opens cut = some selectedBook ∧
      wirePriceBook h reading (other h.side) duty episode opens cut = some otherBook ∧
      selectedBook.remaining (priceKey sales h.side duty) cut seen = .ok closing.principal ∧
      otherBook.remaining (priceKey sales (other h.side) duty) cut seen = .ok untouched.principal ∧
      untouched = h.opening.debt (other h.side) := by
  have day : legalDay h.wire reading = some h.wire.performanceDay := by
    cases reading with
    | plenum54 => rfl
    | sarbash =>
      by_cases same : h.wire.payerBank = h.wire.creditorBank <;>
        simp_all [legalDay,Wire.performanceDay]
  have distinct : other h.side ≠ h.side := by cases h.side <;> decide
  let debt := h.opening.debt h.side
  let net := debt.principal - (debt.settle h.amount (h.opening.charges h.side).priority).remaining.principal
  let rows := h.wire.performanceDay.toList.map (fun d => (⟨⟨d,0⟩,net⟩ : Delay.Entry))
  refine ⟨_,_,debtBook (priceKey sales h.side duty) episode opens cut debt.principal rows,
    debtBook (priceKey sales (other h.side) duty) episode opens cut (h.opening.debt (other h.side)).principal [],WireConsistency.ledger h cut.day,
    ?_,?_,?_,?_,rfl⟩
  · simp [wirePriceBook,day,rows,net,debt]
  · simp [wirePriceBook,day,distinct]
  · rw [book_balance _ _ _ _ _ _ _ opened clock]
    have bound := remainingPrincipalBound (h.opening.debt h.side) h.amount (h.opening.charges h.side).priority
    dsimp only [rows,net,debt]
    cases d : h.wire.performanceDay with
    | none => simp [balances,Option.toList,posted]
    | some date =>
      by_cases arrived : date ≤ cut.day <;>
        simp [balances,d,Option.toList,posted,Delay.Side.reached,Moment.before,arrived] at * <;> omega
  · rw [book_balance _ _ _ _ _ _ _ opened clock]
    simp [posted,balances]

theorem wire_book_source_gap (h : WireConsistency.History sales B L) (side : Side) (duty episode : K)
    (opens cut : Moment) (same : h.wire.payerBank = h.wire.creditorBank) :
    wirePriceBook h .sarbash side duty episode opens cut = none := by
  simp [wirePriceBook,legalDay,same]

structure WireInstruction (B L : Type) where
  wire : Wire B L
  side : Side
  amount : Nat

private def principalRows (rows : Side → List Delay.Entry) (side : Side) (day paid : Nat) :=
  fun k => if k = side then ⟨⟨day,0⟩,paid⟩ :: rows k else rows k

/-- Переводы заданы в порядке обработки. Каждое исполнение получает
остатки и очередность по своему договору после предшествующего платежа. -/
inductive WireJournal (sales : Sales K P I) [DecidableEq K] [DecidableEq B] (reading : Reading) (cut : Moment) :
    Accounts sales → List (WireInstruction B L) → Accounts sales → (Side → List Delay.Entry) → Prop where
  | empty (a) : WireJournal sales reading cut a [] a (fun _ => [])
  | skip {a last w ws rows} (pending : ∃ day, legalDay w.wire reading = some day ∧
        ∀ d, day = some d → cut.day < d)
      (tail : WireJournal sales reading cut a ws last rows) :
      WireJournal sales reading cut a (w::ws) last rows
  | post {a last w ws rows d receipt} (date : legalDay w.wire reading = some (some d))
      (arrived : d ≤ cut.day)
      (bank : a.payById (sales.contract w.side).id d w.amount = .ok receipt)
      (tail : WireJournal sales reading cut receipt.after ws last rows) :
      WireJournal sales reading cut a (w::ws) last
        (principalRows rows w.side d ((a.debt w.side).principal -
          ((a.debt w.side).settle w.amount (a.charges w.side).priority).remaining.principal))

private theorem lookup_side (sales : Sales K P I) (k : Side) :
    sales.lookup (sales.contract k).id = some k := by
  cases k
  · exact (lookupContractIds sales).1
  · exact (lookupContractIds sales).2

theorem wire_journal_exists (reading : Reading) (cut : Moment) (ws : List (WireInstruction B L))
    (known : ∀ w ∈ ws, (legalDay w.wire reading).isSome = true) (a : Accounts sales) :
    ∃ last rows, WireJournal sales reading cut a ws last rows := by
  induction ws generalizing a with
  | nil => exact ⟨_,_,.empty a⟩
  | cons w ws ih =>
    have tail := ih (fun v mem => known v (.tail w mem))
    have valid := known w (.head ws)
    cases date : legalDay w.wire reading with
    | none => simp [date] at valid
    | some day =>
      by_cases pending : ∀ d, day = some d → cut.day < d
      · obtain ⟨last,rows,run⟩ := tail a
        exact ⟨last,rows,.skip ⟨day,date,pending⟩ run⟩
      · cases day with
        | none => simp at pending
        | some d =>
          have found := designatedResult a _ d w.amount w.side (lookup_side sales w.side)
          cases bank : a.payById (sales.contract w.side).id d w.amount with
          | error => simp [bank,Except.map] at found
          | ok receipt =>
            obtain ⟨last,rows,run⟩ := tail receipt.after
            exact ⟨last,_,.post date (by simpa using pending) bank run⟩

theorem wire_journal_conserves {reading : Reading} {cut : Moment} {a last : Accounts sales}
    {ws : List (WireInstruction B L)} {rows : Side → List Delay.Entry}
    (journal : WireJournal sales reading cut a ws last rows) (side : Side) :
    (last.debt side).principal + posted cut (rows side) = (a.debt side).principal := by
  induction journal with
  | empty => simp [posted]
  | skip _ _ ih => exact ih
  | @post a last w _ rows d receipt _ arrived bank _ ih =>
    have found := designatedResult a _ d w.amount w.side (lookup_side sales w.side)
    simp only [bank,Except.map,Except.ok.injEq,Prod.mk.injEq] at found
    by_cases same : side = w.side
    · subst side
      have visible : Delay.Side.atEvent.reached cut ⟨d,0⟩ = true := by
        simp [Delay.Side.reached,Moment.before]; omega
      have split (p : Nat) : posted cut (⟨⟨d,0⟩,p⟩ :: rows w.side) = p + posted cut (rows w.side) := by
        unfold posted
        simp only [List.foldl_cons,visible,if_true,Nat.zero_add]
        exact posted_shift cut _ _
      have bound := remainingPrincipalBound (a.debt w.side) w.amount (a.charges w.side).priority
      rw [found.1] at ih
      simp [principalRows,split]
      omega
    · have otherSide : side = other w.side := by cases side <;> cases h : w.side <;> simp_all [other]
      simp only [principalRows,if_neg same]
      rw [otherSide,found.2.1] at ih
      simpa [otherSide] using ih

theorem wire_journal_iff_dates (reading : Reading) (cut : Moment) (ws : List (WireInstruction B L))
    (a : Accounts sales) : (∃ last rows, WireJournal sales reading cut a ws last rows) ↔
      ∀ w ∈ ws, (legalDay w.wire reading).isSome = true := by
  constructor
  · rintro ⟨last,rows,run⟩
    induction run with
    | empty => simp
    | skip pending _ ih =>
      obtain ⟨day,date,_⟩ := pending
      intro w mem
      rcases List.mem_cons.mp mem with rfl | m
      · simp [date]
      · exact ih _ m
    | post date _ _ _ ih =>
      intro w mem
      rcases List.mem_cons.mp mem with rfl | m
      · simp [date]
      · exact ih _ m
  · exact fun known => wire_journal_exists reading cut ws known a

theorem wire_journal_unique {reading : Reading} {cut : Moment} {a x y : Accounts sales}
    {ws : List (WireInstruction B L)} {rs ss : Side → List Delay.Entry}
    (one : WireJournal sales reading cut a ws x rs) (two : WireJournal sales reading cut a ws y ss) :
    x = y ∧ rs = ss := by
  induction one generalizing y ss with
  | empty => cases two; exact ⟨rfl,rfl⟩
  | skip pending _ ih =>
    cases two with
    | skip _ tail => exact ih tail
    | post date arrived _ _ =>
      obtain ⟨day,eq,future⟩ := pending
      cases Option.some.inj (eq.symm.trans date)
      exact False.elim (Nat.not_lt_of_ge arrived (future _ rfl))
  | post date arrived bank _ ih =>
    cases two with
    | skip pending _ =>
      obtain ⟨day,eq,future⟩ := pending
      cases Option.some.inj (eq.symm.trans date)
      exact False.elim (Nat.not_lt_of_ge arrived (future _ rfl))
    | post date' _ bank' tail =>
      cases Option.some.inj (Option.some.inj (date.symm.trans date'))
      cases Except.ok.inj (bank.symm.trans bank')
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

theorem wire_history_books_agree (a : Accounts sales) (reading : Reading) (ws : List (WireInstruction B L))
    (duty episode : K) (opens cut seen : Moment) (opened : cut.before opens = false)
    (clock : seen.before cut = false) (known : ∀ w ∈ ws, (legalDay w.wire reading).isSome = true) :
    ∃ last rows, WireJournal sales reading cut a ws last rows ∧ ∀ k,
      (debtBook (priceKey sales k duty) episode opens cut (a.debt k).principal (rows k)).remaining
        (priceKey sales k duty) cut seen = .ok (last.debt k).principal := by
  obtain ⟨last,rows,run⟩ := wire_journal_exists reading cut ws known a
  refine ⟨last,rows,run,fun k => ?_⟩
  rw [book_balance _ _ _ _ _ _ _ opened clock]
  have sum := wire_journal_conserves run k
  congr 1
  omega

/-- Хронология известных дат зачисления; внутри одного дня используется порядок журнала. -/
def wireChronology [DecidableEq B] (reading : Reading) : List (WireInstruction B L) → Prop
  | [] => True
  | w :: rest => (∀ d, legalDay w.wire reading = some (some d) →
      ∀ next ∈ rest, ∀ n, legalDay next.wire reading = some (some n) → d ≤ n) ∧
      wireChronology reading rest

private theorem posted_later_wire (early : Moment) (ws : List (WireInstruction B L))
    {reading : Reading} {cut : Moment} {a last : Accounts sales} {rows : Side → List Delay.Entry}
    (journal : WireJournal sales reading cut a ws last rows)
    (future : ∀ w ∈ ws, ∀ day, legalDay w.wire reading = some (some day) → early.day < day)
    (k : Side) : posted early (rows k) = 0 := by
  induction journal with
  | empty => rfl
  | skip _ _ ih => exact ih (fun w mem => future w (.tail _ mem))
  | @post _ _ w _ _ d _ date _ _ _ ih =>
    have later := future w (.head _) d date
    have invisible : Delay.Side.atEvent.reached early ⟨d,0⟩ = false := by
      simp [Delay.Side.reached,Moment.before,later]
    have zero := ih (fun v mem => future v (.tail _ mem))
    by_cases same : k = w.side <;> simp [principalRows,same,posted,invisible] at zero ⊢ <;> exact zero

private theorem posted_same_day_prefix {reading : Reading} {early late : Moment}
    (ordered : early.day ≤ late.day) {ws : List (WireInstruction B L)} {a x y : Accounts sales}
    {rs ss : Side → List Delay.Entry} (later : WireJournal sales reading late a ws y ss)
    (prior : WireJournal sales reading early a ws x rs) (chronology : wireChronology reading ws)
    (k : Side) : posted early (ss k) = posted early (rs k) := by
  induction later generalizing x rs with
  | empty => cases prior; rfl
  | skip pending _ ih =>
    cases prior with
    | skip _ tail => exact ih tail chronology.2
    | post date arrived _ _ =>
      obtain ⟨day,eq,future⟩ := pending
      cases Option.some.inj (eq.symm.trans date)
      have := future _ rfl
      omega
  | @post a last w ws rows d receipt date _ bank tail ih =>
    cases prior with
    | skip pending earlyTail =>
      obtain ⟨day,eq,future⟩ := pending
      cases Option.some.inj (eq.symm.trans date)
      have laterDay := future _ rfl
      have allFuture : ∀ v ∈ ws, ∀ n, legalDay v.wire reading = some (some n) → early.day < n :=
        fun v mem n known => Nat.lt_of_lt_of_le laterDay (chronology.1 d date v mem n known)
      have invisible : Delay.Side.atEvent.reached early ⟨d,0⟩ = false := by
        simp [Delay.Side.reached,Moment.before,laterDay]
      rw [posted_later_wire early ws earlyTail allFuture k]
      have zero := posted_later_wire early ws tail allFuture k
      by_cases same : k = w.side <;> simp [principalRows,same,posted,invisible] at zero ⊢ <;> exact zero
    | post date' arrived bank' earlyTail =>
      cases Option.some.inj (Option.some.inj (date.symm.trans date'))
      cases Except.ok.inj (bank.symm.trans bank')
      have equal := ih earlyTail chronology.2
      have cons (row : Delay.Entry) (xs : List Delay.Entry) :
          posted early (row :: xs) = (if Delay.Side.atEvent.reached early row.when then row.amount else 0) +
            posted early xs := by
        unfold posted
        simp only [List.foldl_cons,Nat.zero_add]
        exact posted_shift early _ _
      by_cases same : k = w.side <;> simp [principalRows,same,cons] at equal ⊢ <;> rw [equal]

theorem wire_book_all_dates (a : Accounts sales) (reading : Reading) (ws : List (WireInstruction B L))
    (duty episode : K) (opens horizon : Moment) (chronology : wireChronology reading ws)
    (known : ∀ w ∈ ws, (legalDay w.wire reading).isSome = true) :
    ∃ last rows, WireJournal sales reading horizon a ws last rows ∧ ∀ cut seen,
      cut.before opens = false → horizon.before cut = false → seen.before cut = false →
      ∀ account entries, WireJournal sales reading cut a ws account entries → ∀ k,
      (debtBook (priceKey sales k duty) episode opens horizon (a.debt k).principal (rows k)).remaining
        (priceKey sales k duty) cut seen = .ok (account.debt k).principal := by
  obtain ⟨last,rows,run⟩ := wire_journal_exists reading horizon ws known a
  refine ⟨last,rows,run,?_⟩
  intro cut seen opened complete clock account entries prior k
  have days : cut.day ≤ horizon.day := by simp [Moment.before] at complete; omega
  rw [book_balance_through _ _ _ _ _ _ _ _ opened clock complete,posted_same_day_prefix days run prior chronology k]
  have sum := wire_journal_conserves prior k
  congr 1
  omega

private theorem journal_day_entries {reading : Reading} {cut : Moment} {a last : Accounts sales}
    {ws : List (WireInstruction B L)} {rows : Side → List Delay.Entry}
    (journal : WireJournal sales reading cut a ws last rows) :
    ∀ k, ∀ e ∈ rows k, e.when.withinDay = 0 := by
  induction journal with
  | empty => simp
  | skip _ _ ih => exact ih
  | @post _ _ w _ _ _ _ _ _ _ _ ih =>
    intro k e mem
    by_cases same : k = w.side
    · simp [principalRows,same] at mem
      rcases mem with rfl | m
      · rfl
      · exact ih _ _ m
    · exact ih _ _ (by simpa [principalRows,same] using mem)

private def datedAmount (e : Delay.Entry) : RecipientPayment.AmountOnDay := ⟨e.when.day,e.amount⟩

private theorem payment_days_agree (rows : List Delay.Entry) (day : Nat)
    (midnight : ∀ e ∈ rows, e.when.withinDay = 0) :
    Security.totalBy (rows.map datedAmount) day = posted ⟨day,0⟩ rows := by
  let cut : Moment := ⟨day,0⟩
  have fold (xs : List Delay.Entry) (zero : ∀ e ∈ xs, e.when.withinDay = 0) (start : Nat) :
      (xs.map datedAmount).foldl (fun n e => if e.day ≤ day then n+e.amount else n) start =
        posted cut xs start := by
    induction xs generalizing start with
    | nil => rfl
    | cons e xs ih =>
      have test : Delay.Side.atEvent.reached cut e.when = decide (e.when.day ≤ day) := by
        by_cases le : e.when.day ≤ day <;> simp [cut,Delay.Side.reached,Moment.before,zero e (.head _),le,Nat.not_lt.mpr,Nat.lt_of_not_ge]
      simp only [List.map_cons,List.foldl_cons,datedAmount,posted,test,decide_eq_true_eq]
      exact ih (fun x mem => zero x (.tail _ mem)) _
  exact fold rows midnight 0

/-- График погашения цены и проводки только по основной сумме. -/
def wireInstallments (a : Accounts sales) (k : Side) (duty : K) (opens : Nat)
    (due : List RecipientPayment.AmountOnDay) (covers : (due.map RecipientPayment.AmountOnDay.amount).foldl (· + ·) 0 =
      (a.debt k).principal) (rows : Side → List Delay.Entry) : Security.Installments K P :=
  ⟨duty,sales.buyer,sales.seller,opens,(a.debt k).principal,due,covers,(rows k).map datedAmount⟩

theorem wire_interest_base {a last : Accounts sales} {reading : Reading} {ws : List (WireInstruction B L)}
    {horizon : Moment} {rows : Side → List Delay.Entry} (run : WireJournal sales reading horizon a ws last rows)
    (chronology : wireChronology reading ws) (k : Side) (duty episode currency district : K)
    (opens day : Nat) (opened : opens ≤ day) (within : day ≤ horizon.day)
    (due : List RecipientPayment.AmountOnDay) (covers : (due.map RecipientPayment.AmountOnDay.amount).foldl (· + ·) 0 =
      (a.debt k).principal) (rates : Damages.DefaultInterest.Rates K) (liable : Nat → Penalty.Liability)
    (firstLate : Nat) {prior : Accounts sales} {entries : Side → List Delay.Entry}
    (early : WireJournal sales reading ⟨day,0⟩ a ws prior entries) :
    let installments := wireInstallments a k duty opens due covers rows
    let interest := Damages.DefaultInterest.ofInstallments (sales.contract k).id episode currency district
      installments firstLate horizon rates liable
    let paid := (a.debt k).principal - (prior.debt k).principal
    (interest.incident.breachOn (day+1)).getD 0 =
      min (prior.debt k).principal (Security.totalBy due day - paid) := by
  have eq := payment_days_agree (rows k) day (journal_day_entries run k)
  rw [posted_same_day_prefix (early := ⟨day,0⟩) within run early chronology k] at eq
  have balance := wire_journal_conserves early k
  have amount : Security.totalBy ((rows k).map datedAmount) day =
      (a.debt k).principal - (prior.debt k).principal := by omega
  have left : (a.debt k).principal - ((a.debt k).principal - (prior.debt k).principal) =
      (prior.debt k).principal := by omega
  dsimp only
  change (if _ = 0 then (none : Option Nat) else some ((wireInstallments a k duty opens due covers rows).position day).due).getD 0 = _
  simp [wireInstallments,Security.Installments.position,Security.Installments.positionAfterReturns,
    Nat.not_lt_of_ge opened,amount,left]
  split <;> simp_all

private theorem posted_installment_events (xs : List RecipientPayment.AmountOnDay) (stamp : Nat → Moment)
    (day : Nat) (active : ∀ d, Delay.Side.atEvent.reached ⟨day+1,0⟩ (stamp d) = decide (d ≤ day)) :
    posted ⟨day+1,0⟩ (xs.map (fun x => ⟨stamp x.day,x.amount⟩)) = Security.totalBy xs day := by
  have fold (ys : List RecipientPayment.AmountOnDay) (start : Nat) :
      posted ⟨day+1,0⟩ (ys.map (fun x => ⟨stamp x.day,x.amount⟩)) start =
        ys.foldl (fun n x => if x.day ≤ day then n+x.amount else n) start := by
    induction ys generalizing start with
    | nil => rfl
    | cons x ys ih =>
      simp only [posted,List.map_cons,List.foldl_cons,active,decide_eq_true_eq]
      exact ih _
  exact fold xs 0

/-- На начало дня фактически просроченная часть графика совпадает с базой
процентов. Срок и платежи за предыдущий день учтены с обеих сторон. -/
theorem installment_delay_base (debt : Security.Installments K P) (contract episode : K)
    (firstLate day : Nat) (horizon : Moment) (opened : debt.openedOn ≤ day) :
    let schedule := Delay.Schedule.ofInstallments contract episode debt firstLate horizon
    let past := (schedule.portions .atEvent ⟨day+1,0⟩).2
    past.hi - past.lo = (debt.position day).due := by
  let cut : Moment := ⟨day+1,0⟩
  let s := Delay.Schedule.ofInstallments contract episode debt firstLate horizon
  have payments : posted cut s.paid = Security.totalBy debt.payments day := by
    apply posted_installment_events debt.payments (fun d => ⟨d,24⟩)
    intro d
    by_cases h : d ≤ day <;> simp [Delay.Side.reached,Moment.before,h] <;> omega
  have dues : posted cut s.due = Security.totalBy debt.schedule day := by
    apply posted_installment_events debt.schedule (fun d => ⟨d+1,0⟩)
    intro d
    by_cases h : d ≤ day <;> simp [Delay.Side.reached,Moment.before,h] <;> omega
  have stock : Delay.Side.atEvent.reached cut s.opens = true := by
    simp [cut,s,Delay.Schedule.ofInstallments,Delay.Side.reached,Moment.before]; omega
  change max (min debt.principal (posted cut s.paid))
      (min (if Delay.Side.atEvent.reached cut s.opens then debt.principal else 0) (posted cut s.due)) -
      min debt.principal (posted cut s.paid) = _
  rw [payments,dues,stock]
  simp [Security.Installments.position,Security.Installments.positionAfterReturns,Nat.not_lt_of_ge opened]
  omega

theorem installment_interest_adjustment (debt : Security.Installments K P) (contract episode currency district : K)
    (firstLate day : Nat) (horizon seen : Moment) (opened : debt.openedOn ≤ day)
    (rates : Damages.DefaultInterest.Rates K) (liable : Nat → Penalty.Liability)
    (c : Delay.Case K P) (same : c.schedule = Delay.Schedule.ofInstallments contract episode debt firstLate horizon)
    (p : Delay.Position) (position : c.position c.whole ⟨day+1,0⟩ seen = .ok p) :
    let a := Damages.DefaultInterest.ofInstallments contract episode currency district debt firstLate horizon rates liable
    let opening := (a.incident.breachOn (day+1)).getD 0
    ((c.bindAccount a).bind fun b => b.eligibleBase true (day+1) seen opening) =
      if (debt.position day).due = 0 then .ok 0
      else match p.interestExcluded.exact with
        | none => .error (.responsibility (day+1))
        | some n => if p.pastDue-n > (debt.position day).due then .error .scope else .ok (p.pastDue-n) := by
  let a := Damages.DefaultInterest.ofInstallments contract episode currency district debt firstLate horizon rates liable
  have ref : a.ref = c.schedule.ref := by rw [same]; rfl
  have raw := installment_delay_base debt contract episode firstLate day horizon opened
  rw [← same] at raw
  have opening : (a.incident.breachOn (day+1)).getD 0 = (debt.position day).due := by
    change (if _ = 0 then (none : Option Nat) else some (debt.position day).due).getD 0 = _
    split <;> simp_all
  change ((c.bindAccount a).bind fun b => b.eligibleBase true (day+1) seen _) = _
  rw [opening]
  have clear : a.baseDuringDelay = none := rfl
  simp only [Delay.Case.bindAccount,ref,bne_self_eq_false,clear,Option.isSome_none,
    Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure,Damages.DefaultInterest.Account.eligibleBase]
  by_cases zero : (debt.position day).due = 0
  · simp [zero]
  · have nz : ((debt.position day).due == 0) = false := by simp [zero]
    cases known : p.interestExcluded.exact <;>
      simp [zero,nz,raw,position,known,Except.bind,bind,Except.mapError,pure,Except.pure] <;> omega

structure WireCase (sales : Sales K P I) (B L : Type) where
  opening : Accounts sales
  wires : List (WireInstruction B L)
  duty : K
  episode : K
  opens : Nat
  due : Side → List RecipientPayment.AmountOnDay
  covers : ∀ k, ((due k).map RecipientPayment.AmountOnDay.amount).foldl (· + ·) 0 = (opening.debt k).principal
  currency : K
  district : K
  firstLate : Side → Nat
  rates : Damages.DefaultInterest.Rates K
  liability : Nat → Penalty.Liability

inductive WireQuantity where | closingPrice | nextOpeningBase
inductive WireRule where | bank | discharge | interest | delaySchedule

private def projectedAmount (h : WireCase sales B L) (bank : Accounts sales) (k : Side) (day : Nat) :
    WireQuantity → Nat
  | .closingPrice => (bank.debt k).principal
  | .nextOpeningBase =>
    let paid := (h.opening.debt k).principal - (bank.debt k).principal
    min (bank.debt k).principal (Security.totalBy (h.due k) day - paid)

private def installmentsAt (h : WireCase sales B L) (k : Side) (rows : Side → List Delay.Entry) :=
  wireInstallments h.opening k h.duty h.opens (h.due k) (h.covers k) rows

def wireModel (sales : Sales K P I) (B L : Type) [DecidableEq B] :
    Model (WireCase sales B L) Reading WireRule (Side × Nat × WireQuantity) Nat
      (Side → Nat → WireQuantity → Nat) where
  admissible a := a.knownThrough.before a.cut = false ∧ a.history.opens ≤ a.cut.day ∧
    wireChronology a.reading a.history.wires ∧
    ∀ w ∈ a.history.wires, (legalDay w.wire a.reading).isSome = true
  possible a out := ∀ day, a.history.opens ≤ day → day ≤ a.cut.day →
    ∃ bank entries, WireJournal sales a.reading ⟨day,0⟩ a.history.opening a.history.wires bank entries ∧
      ∀ k q, out k day q = projectedAmount a.history bank k day q
  derives a rule claim n :=
    let h := a.history
    let (k,day,q) := claim
    h.opens ≤ day ∧ (match q with | .closingPrice => day | .nextOpeningBase => day+1) ≤ a.cut.day ∧
    match rule,q with
    | .bank,.closingPrice => ∃ bank entries, WireJournal sales a.reading ⟨day,0⟩ h.opening h.wires bank entries ∧
        n = (bank.debt k).principal
    | .discharge,.closingPrice => ∃ bank rows, WireJournal sales a.reading a.cut h.opening h.wires bank rows ∧
        (debtBook (priceKey sales k h.duty) h.episode ⟨h.opens,0⟩ a.cut (h.opening.debt k).principal
          (rows k)).remaining (priceKey sales k h.duty) ⟨day,0⟩ a.knownThrough = .ok n
    | .interest,.nextOpeningBase => ∃ bank rows, WireJournal sales a.reading a.cut h.opening h.wires bank rows ∧
        let acc := Damages.DefaultInterest.ofInstallments (sales.contract k).id h.episode h.currency h.district
          (installmentsAt h k rows) (h.firstLate k) a.cut h.rates h.liability
        n = (acc.incident.breachOn (day+1)).getD 0
    | .delaySchedule,.nextOpeningBase => ∃ bank rows, WireJournal sales a.reading a.cut h.opening h.wires bank rows ∧
        let s := Delay.Schedule.ofInstallments (sales.contract k).id h.episode (installmentsAt h k rows) (h.firstLate k) a.cut
        let past := (s.portions .atEvent ⟨day+1,0⟩).2
        n = past.hi - past.lo
    | _,_ => False
  satisfies out claim n := n = out claim.1 claim.2.1 claim.2.2
  gap a _ := ∃ w ∈ a.history.wires, legalDay w.wire a.reading = none

theorem wire_rules_jointly_realizable : JointlyRealizable (wireModel sales B L) := by
  intro a ⟨clock,_,chrono,known⟩
  let h := a.history
  have runs (day : Nat) := wire_journal_exists a.reading ⟨day,0⟩ h.wires known h.opening
  let bank := fun d => Classical.choose (runs d)
  have prior (d : Nat) := Classical.choose_spec (Classical.choose_spec (runs d))
  let out := fun k d q => projectedAmount h (bank d) k d q
  refine ⟨out,?_,?_⟩
  · intro day _ _
    exact ⟨_,_,prior day,fun _ _ => rfl⟩
  · intro rule ⟨k,day,q⟩ n ⟨opened,bound,claim⟩
    change n = projectedAmount h (bank day) k day q
    cases rule <;> cases q <;> try exact False.elim claim
    case bank.closingPrice =>
      obtain ⟨_,_,r,eq⟩ := claim
      rw [(wire_journal_unique r (prior day)).1] at eq
      exact eq
    case discharge.closingPrice =>
      change day ≤ a.cut.day at bound
      obtain ⟨_,rows,run,read⟩ := claim
      have complete : a.cut.before ⟨day,0⟩ = false := by simp [Moment.before]; omega
      have seen := DatedObservations.le_trans complete clock
      have start : (⟨day,0⟩ : Moment).before ⟨h.opens,0⟩ = false := by simp [Moment.before]; exact opened
      rw [book_balance_through _ _ _ _ _ _ _ _ start seen complete,
        posted_same_day_prefix (early := ⟨day,0⟩) bound run (prior day) chrono k] at read
      have val := Except.ok.inj read
      have sum := wire_journal_conserves (prior day) k
      change ((bank day).debt k).principal + posted ⟨day,0⟩ _ = (h.opening.debt k).principal at sum
      change (h.opening.debt k).principal - posted ⟨day,0⟩ _ = n at val
      change n = ((bank day).debt k).principal
      omega
    case interest.nextOpeningBase =>
      change day+1 ≤ a.cut.day at bound
      obtain ⟨_,_,run,eq⟩ := claim
      exact eq.trans (wire_interest_base run chrono k h.duty h.episode h.currency h.district h.opens day
        opened (by omega) (h.due k) (h.covers k) h.rates h.liability (h.firstLate k) (prior day))
    case delaySchedule.nextOpeningBase =>
      change day+1 ≤ a.cut.day at bound
      obtain ⟨_,rows,run,eq⟩ := claim
      let debt := installmentsAt h k rows
      have raw := installment_delay_base debt (sales.contract k).id h.episode (h.firstLate k) day a.cut opened
      have interest := wire_interest_base run chrono k h.duty h.episode h.currency h.district h.opens day
        opened (by omega) (h.due k) (h.covers k) h.rates h.liability (h.firstLate k) (prior day)
      change (if (debt.position day).due = 0 then (none : Option Nat) else some (debt.position day).due).getD 0 =
        projectedAmount h (bank day) k day .nextOpeningBase at interest
      exact (eq.trans raw).trans (by split at interest <;> simp_all)

/-- Все четыре правила дают вывод на допустимом срезе. Оба расчёта цены
возвращают одну сумму, оба расчёта исходной просрочки — другую общую величину. -/
theorem wire_four_results (a : Assessment (WireCase sales B L) Reading)
    (valid : (wireModel sales B L).admissible a) (k : Side) (day : Nat)
    (opened : a.history.opens ≤ day) (within : day+1 ≤ a.cut.day) :
    ∃ price base, (wireModel sales B L).derives a .bank (k,day,.closingPrice) price ∧
      (wireModel sales B L).derives a .discharge (k,day,.closingPrice) price ∧
      (wireModel sales B L).derives a .interest (k,day,.nextOpeningBase) base ∧
      (wireModel sales B L).derives a .delaySchedule (k,day,.nextOpeningBase) base := by
  obtain ⟨clock,_,chrono,known⟩ := valid
  let h := a.history
  have today : day ≤ a.cut.day := by omega
  have complete : a.cut.before ⟨day,0⟩ = false := by simp [Moment.before]; omega
  have start : (⟨day,0⟩ : Moment).before ⟨h.opens,0⟩ = false := by simp [Moment.before]; exact opened
  obtain ⟨last,rows,run,read⟩ := wire_book_all_dates h.opening a.reading h.wires h.duty h.episode
    ⟨h.opens,0⟩ a.cut chrono known
  obtain ⟨prior,entries,early⟩ := wire_journal_exists a.reading ⟨day,0⟩ h.wires known h.opening
  let debt := installmentsAt h k rows
  let base := (debt.position day).due
  refine ⟨(prior.debt k).principal,base,⟨opened,today,prior,entries,early,rfl⟩,
    ⟨opened,today,last,rows,run,read _ _ start complete (DatedObservations.le_trans complete clock) _ _ early k⟩,
    ⟨opened,within,last,rows,run,?_⟩,⟨opened,within,last,rows,run,?_⟩⟩
  · change base = (if base = 0 then (none : Option Nat) else some base).getD 0
    split <;> simp_all
  · exact (installment_delay_base debt _ _ _ day _ opened).symm

private theorem journal_through_day {reading : Reading} {cut : Moment} {a last : Accounts sales}
    {ws : List (WireInstruction B L)} {rows : Side → List Delay.Entry}
    (journal : WireJournal sales reading cut a ws last rows) :
    ∀ k, ∀ e ∈ rows k, e.when.day ≤ cut.day := by
  induction journal with
  | empty => simp
  | skip _ _ ih => exact ih
  | @post _ _ w _ _ _ _ _ arrived _ _ ih =>
    intro k e mem
    by_cases same : k = w.side
    · simp [principalRows,same] at mem
      rcases mem with rfl | m
      · exact arrived
      · exact ih _ _ m
    · exact ih _ _ (by simpa [principalRows,same] using mem)

private theorem paid_by_cut (xs : List Delay.Entry) (day horizon : Nat)
    (within : ∀ e ∈ xs, e.when.day ≤ horizon) :
    Security.totalBy (xs.map datedAmount) day = Security.totalBy (xs.map datedAmount) (min day horizon) := by
  unfold Security.totalBy
  generalize (0 : Nat) = start
  induction xs generalizing start with
  | nil => rfl
  | cons e xs ih =>
    have bound := within e (.head _)
    have tail := ih (fun x mem => within x (.tail _ mem))
    simp only [List.map_cons,List.foldl_cons,datedAmount]
    by_cases yes : e.when.day ≤ day
    · simp [yes,Nat.le_min.mpr ⟨yes,bound⟩,tail]
    · have no : ¬e.when.day ≤ min day horizon := by omega
      simp [yes,no,tail]

/-- Расчёт процентов получает остатки банковской модели и сроки взносов.
Список банковских проводок для построения этого счёта не требуется. -/
def wireInterestFromBalances (h : WireCase sales B L) (horizon : Moment) (k : Side)
    (price : Nat → Nat) : Damages.DefaultInterest.Account K P :=
  let installments := installmentsAt h k (fun _ => [])
  let a := Damages.DefaultInterest.ofInstallments (sales.contract k).id h.episode h.currency h.district
    installments (h.firstLate k) horizon h.rates h.liability
  let breach : Nat → Option Nat
    | 0 => none
    | day+1 =>
      let remaining := price (min day horizon.day)
      let paid := (h.opening.debt k).principal - remaining
      let base := min remaining (Security.totalBy (h.due k) day - paid)
      if day < h.opens || base == 0 then none else some base
  {a with incident := {a.incident with breachOn := breach}}

theorem interest_account_of_joint_outcome (a : Assessment (WireCase sales B L) Reading)
    (valid : (wireModel sales B L).admissible a) {out} (possible : (wireModel sales B L).possible a out)
    {last rows} (journal : WireJournal sales a.reading a.cut a.history.opening a.history.wires last rows) (k : Side) :
    let h := a.history
    wireInterestFromBalances h a.cut k (fun day => out k day .closingPrice) =
      Damages.DefaultInterest.ofInstallments (sales.contract k).id h.episode h.currency h.district
        (installmentsAt h k rows) (h.firstLate k) a.cut h.rates h.liability := by
  let h := a.history
  let debt := installmentsAt h k rows
  let other := wireInterestFromBalances h a.cut k (fun day => out k day .closingPrice)
  suffices same : other.incident.breachOn = (Penalty.installmentDelay debt h.liability).breachOn by
    change {other with incident := {other.incident with breachOn := other.incident.breachOn}} = _
    rw [same]
    rfl
  funext t
  cases t with
  | zero => rfl
  | succ day =>
    let d := min day a.cut.day
    let price := out k d .closingPrice
    let paid := (h.opening.debt k).principal - price
    let base := min price (Security.totalBy (h.due k) day - paid)
    change (if day < h.opens || base == 0 then none else some base) =
      (if (debt.position day).due = 0 then none else some (debt.position day).due)
    by_cases before : day < h.opens
    · simp [before,debt,installmentsAt,wireInstallments,Security.Installments.position,
        Security.Installments.positionAfterReturns]
    · have opened : h.opens ≤ d := Nat.le_min.mpr ⟨by omega,valid.2.1⟩
      obtain ⟨bank,entries,run,read⟩ := possible d opened (Nat.min_le_right ..)
      have balance : price = (bank.debt k).principal := read k .closingPrice
      have count := payment_days_agree (rows k) d (journal_day_entries journal k)
      rw [posted_same_day_prefix (early := ⟨d,0⟩) (Nat.min_le_right ..) journal run valid.2.2.1 k] at count
      have sum := wire_journal_conserves run k
      have counted := paid_by_cut (rows k) day a.cut.day (journal_through_day journal k)
      change _ = Security.totalBy ((rows k).map datedAmount) d at counted
      change (bank.debt k).principal + posted ⟨d,0⟩ (entries k) = (h.opening.debt k).principal at sum
      rw [← balance,← count,← counted] at sum
      have amount : Security.totalBy ((rows k).map datedAmount) day = paid := by dsimp [paid]; omega
      have left : (h.opening.debt k).principal - paid = price := by dsimp [paid]; omega
      have correct : (debt.position day).due = base := by
        simp [debt,installmentsAt,wireInstallments,Security.Installments.position,
          Security.Installments.positionAfterReturns,before,amount,left,base]
      simp [correct,before]

theorem wire_rules_with_accrual (a : Assessment (WireCase sales B L) Reading)
    (valid : (wireModel sales B L).admissible a) :
    ∃ out last rows, (wireModel sales B L).possible a out ∧
      (∀ rule claim n, (wireModel sales B L).derives a rule claim n →
        (wireModel sales B L).satisfies out claim n) ∧
      WireJournal sales a.reading a.cut a.history.opening a.history.wires last rows ∧
      ∀ k (cut : Moment) (c : Delay.Case K P),
        let h := a.history
        let bank := wireInterestFromBalances h a.cut k (fun day => out k day .closingPrice)
        let journal := Damages.DefaultInterest.ofInstallments (sales.contract k).id h.episode h.currency h.district
          (installmentsAt h k rows) (h.firstLate k) a.cut h.rates h.liability
        bank.accrued cut a.knownThrough = journal.accrued cut a.knownThrough ∧
          ((c.bindAccount bank).bind fun b => b.accrued cut a.knownThrough) =
          ((c.bindAccount journal).bind fun b => b.accrued cut a.knownThrough) := by
  obtain ⟨out,possible,laws⟩ := wire_rules_jointly_realizable a valid
  obtain ⟨last,rows,run⟩ := wire_journal_exists a.reading a.cut a.history.wires valid.2.2.2 a.history.opening
  refine ⟨out,last,rows,possible,laws,run,?_⟩
  intro k cut c
  dsimp only
  rw [interest_account_of_joint_outcome a valid possible run k]
  exact ⟨rfl,rfl⟩

/-- Кандидат в начало эпизода определяется по остаткам. Дата, ранее
записанная в реквизитах счёта, не участвует в поиске. -/
theorem wire_episode_starts (a : Assessment (WireCase sales B L) Reading)
    (valid : (wireModel sales B L).admissible a) {out} (possible : (wireModel sales B L).possible a out)
    {last rows} (journal : WireJournal sales a.reading a.cut a.history.opening a.history.wires last rows)
    (k : Side) :
    let h := a.history
    let bank := wireInterestFromBalances h a.cut k (fun day => out k day .closingPrice)
    let starts := Damages.DefaultInterest.episodeStarts (fun day => (bank.incident.breachOn day).getD 0)
      h.opens a.cut.day
    let debt := installmentsAt h k rows
    starts = Damages.DefaultInterest.installmentStarts debt a.cut.day ∧
      ∀ d, h.opens < d → d ≤ a.cut.day →
        (d ∈ starts ↔ (Damages.DefaultInterest.ofInstallments (sales.contract k).id h.episode h.currency h.district
          debt d a.cut h.rates h.liability).hasDelay a.cut a.knownThrough = .ok true) := by
  dsimp only
  rw [interest_account_of_joint_outcome a valid possible journal k]
  constructor
  · rfl
  · intro d opened within
    rw [Damages.DefaultInterest.mem_episodeStarts]
    let debt := installmentsAt a.history k rows
    let incident := Penalty.installmentDelay debt a.history.liability
    have past : a.cut.before ⟨d,0⟩ = false := by simp [Moment.before]; omega
    have complete : a.cut.before a.cut = false := by simp [Moment.before]
    have pos : 0 < d := by omega
    change (_ ∧ _ ∧ (incident.breachOn (d-1)).getD 0 = 0 ∧ 0 < (incident.breachOn d).getD 0) ↔ _
    simp only [Damages.DefaultInterest.Account.hasDelay,Damages.DefaultInterest.ofInstallments,
      valid.1,past,complete,opened,within,pos,incident,Penalty.installmentDelay,
      Bool.false_eq_true,if_false,bne_self_eq_false,Bool.false_or,Bool.true_and,true_and]
    split
    · change _ ↔ (Except.error (.scope : Damages.DefaultInterest.Issue K) : Except _ Bool) = .ok true
      simp_all [debt] <;> omega
    · change _ ↔ (Except.ok (decide (0 < (incident.breachOn d).getD 0)) : Except (Damages.DefaultInterest.Issue K) Bool) = .ok true
      simp_all [incident,debt,Penalty.installmentDelay]

theorem wire_episode_accruals (a : Assessment (WireCase sales B L) Reading)
    (valid : (wireModel sales B L).admissible a) {out} (possible : (wireModel sales B L).possible a out)
    {last rows} (journal : WireJournal sales a.reading a.cut a.history.opening a.history.wires last rows)
    (k : Side) :
    let h := a.history
    let bank := wireInterestFromBalances h a.cut k (fun day => out k day .closingPrice)
    let starts := Damages.DefaultInterest.episodeStarts (fun day => (bank.incident.breachOn day).getD 0)
      h.opens a.cut.day
    starts.map (fun d => (d,({bank with ref := {bank.ref with occurred := ⟨d,0⟩}}).accrued a.cut a.knownThrough)) =
      (Damages.DefaultInterest.installmentStarts (installmentsAt h k rows) a.cut.day).map (fun d =>
        let acc := Damages.DefaultInterest.ofInstallments (sales.contract k).id h.episode h.currency h.district
          (installmentsAt h k rows) d a.cut h.rates h.liability
        (d,acc.accrued a.cut a.knownThrough)) := by
  dsimp only
  rw [interest_account_of_joint_outcome a valid possible journal k]
  rfl

theorem wire_episode_partition (a : Assessment (WireCase sales B L) Reading)
    (valid : (wireModel sales B L).admissible a) {out} (possible : (wireModel sales B L).possible a out)
    {last rows} (journal : WireJournal sales a.reading a.cut a.history.opening a.history.wires last rows)
    (k : Side) (day : Nat) (afterOpen : a.history.opens < day) (within : day ≤ a.cut.day) :
    let h := a.history
    let bank := wireInterestFromBalances h a.cut k (fun d => out k d .closingPrice)
    let base := fun d => (bank.incident.breachOn d).getD 0
    let starts := Damages.DefaultInterest.installmentStarts (installmentsAt h k rows) a.cut.day
    0 < base day ↔ ∃ s, (starts.filter (fun x => decide (x = s))).length = 1 ∧
      Damages.DefaultInterest.inEpisode base s day ∧ ∀ t, t ∈ starts →
        Damages.DefaultInterest.inEpisode base t day → t = s := by
  let base := fun d => ((wireInterestFromBalances a.history a.cut k
    (fun n => out k n .closingPrice)).incident.breachOn d).getD 0
  have zero : base a.history.opens = 0 := by
    cases h : a.history.opens with
    | zero => rfl
    | succ n =>
      change (if n < a.history.opens || _ then (none : Option Nat) else _).getD 0 = 0
      simp [h]
  dsimp only
  rw [← (wire_episode_starts a valid possible journal k).1]
  refine (Damages.DefaultInterest.episode_partition base _ _ day zero afterOpen within).trans ?_
  constructor
  · rintro ⟨s,mem,cover,unique⟩
    exact ⟨s,by rw [Damages.DefaultInterest.episode_start_multiplicity]; exact if_pos mem,cover,unique⟩
  · rintro ⟨s,count,cover,unique⟩
    rw [Damages.DefaultInterest.episode_start_multiplicity] at count
    split at count
    · exact ⟨s,by assumption,cover,unique⟩
    · contradiction

/-- Один исход для банковских правил и для остатка требований о возмещении
по тому же эпизоду. Файл убытков поставляет установленные потери и выплаты. -/
theorem wire_rules_with_compensation (a : Assessment (WireCase sales B L) Reading)
    (valid : (wireModel sales B L).admissible a) :
    ∃ out last rows, (wireModel sales B L).possible a out ∧
      (∀ rule claim n, (wireModel sales B L).derives a rule claim n →
        (wireModel sales B L).satisfies out claim n) ∧
      WireJournal sales a.reading a.cut a.history.opening a.history.wires last rows ∧
      ∀ k (facts : DefaultInterestConsistency.History K P),
        let h := a.history
        let bank := wireInterestFromBalances h a.cut k (fun day => out k day .closingPrice)
        let actual := Damages.DefaultInterest.ofInstallments (sales.contract k).id h.episode h.currency h.district
          (installmentsAt h k rows) (h.firstLate k) a.cut h.rates h.liability
        let caseFile : Assessment (DefaultInterestConsistency.History K P) Unit :=
          ⟨{facts with account := actual},a.cut,a.knownThrough,()⟩
        (DefaultInterestConsistency.model K P).admissible caseFile →
        ∃ report i d, bank.claims facts.file a.cut a.knownThrough = .ok report ∧
          actual.claims facts.file a.cut a.knownThrough = .ok report ∧
          report.interest = .ok i ∧ report.damages = .ok d ∧
          i+d = max report.accrued.amount facts.loss.net -
            (Damages.sumCredits facts.interestRows .paidInterest395 + Damages.sumCredits facts.damageRows .paidDamages) := by
  obtain ⟨out,possible,laws⟩ := wire_rules_jointly_realizable a valid
  obtain ⟨last,rows,run⟩ := wire_journal_exists a.reading a.cut a.history.wires valid.2.2.2 a.history.opening
  refine ⟨out,last,rows,possible,laws,run,?_⟩
  intro k facts
  dsimp only
  rw [interest_account_of_joint_outcome a valid possible run k]
  intro supported
  obtain ⟨report,⟨eq,i,d,interest,damages,total⟩,satisfies⟩ :=
    DefaultInterestConsistency.interest_realizable _ supported
  have computed := satisfies () () (.report _) rfl
  subst report
  exact ⟨_,i,d,computed,computed,interest,damages,total⟩

private def carSales : Sales String String Nat := ⟨"продавец","покупатель",
  ⟨"А",17,120,8,.unsecured⟩,⟨"Б",18,120,8,.unsecured⟩,by decide⟩

private def carTransfer : WireConsistency.History carSales Nat String :=
  ⟨⟨carSales.opening,{costs := 2000,useInterest := 3000},{}⟩,
   ⟨1,2,"Пермь",some 12,some 13⟩,fun _ => "Москва",.first,10000⟩

private def priceAt (h : WireConsistency.History carSales Nat String) (reading : Reading)
    (side : Side) (day : Nat) :=
  let cut : Moment := ⟨day,0⟩
  (wirePriceBook h reading side "цена" "расчёт" ⟨1,0⟩ cut).map
    (fun b => b.remaining (priceKey carSales side "цена") cut cut)

theorem wire_price_example :
    let sameBank := {carTransfer with wire := {carTransfer.wire with payerBank := 2}}
    priceAt carTransfer .sarbash .first 11 = some (.ok 12000) ∧
    priceAt carTransfer .sarbash .first 12 = some (.ok 7000) ∧
    priceAt carTransfer .sarbash .second 12 = some (.ok 12000) ∧
    priceAt sameBank .sarbash .first 13 = none ∧
    priceAt sameBank .plenum54 .first 12 = some (.ok 12000) ∧
    priceAt sameBank .plenum54 .first 13 = some (.ok 7000) := by
  repeat' first | apply And.intro | rfl

private def carWire (day : Nat) (side : Side) (amount : Nat) : WireInstruction Nat String :=
  ⟨{carTransfer.wire with creditedToCreditorBank := some day},side,amount⟩

theorem three_wire_prices :
    ∃ last rows, WireJournal carSales .sarbash ⟨14,0⟩ carTransfer.opening
      [carWire 12 .first 4000,carWire 13 .second 3000,carWire 14 .first 5000] last rows ∧
      (rows .first).map Delay.Entry.amount = [0,4000] ∧ (rows .second).map Delay.Entry.amount = [3000] ∧
      (last.debt .first).principal = 8000 ∧ (last.debt .second).principal = 9000 := by
  refine ⟨_,_,.post rfl (by decide) rfl (.post rfl (by decide) rfl (.post rfl (by decide) rfl (.empty _))),?_⟩
  exact ⟨rfl,rfl,rfl,rfl⟩

private def carInstallments (rows : Side → List Delay.Entry) :=
  wireInstallments carTransfer.opening .first "цена" 1 [⟨11,6000⟩,⟨14,6000⟩] (by decide) rows

private def carInterest (rows : Side → List Delay.Entry) (start := 12) :=
  let rates : Damages.DefaultInterest.Rates String := {
    depositsFrom := 1,keyFrom := 2,ruble := "рубль",
    year := fun _ => .common,deposits := fun _ _ _ => none,keyRate := fun _ => some 36500}
  Damages.DefaultInterest.ofInstallments "А" "просрочка" "рубль" "ЦФО" (carInstallments rows) start ⟨15,0⟩ rates (fun _ => .liable)

set_option smartUnfolding false in
set_option maxHeartbeats 1500000 in
theorem wire_two_interest_episodes :
    ∃ last rows, WireJournal carSales .sarbash ⟨15,0⟩ carTransfer.opening
      [carWire 12 .first 11000,carWire 15 .first 6000] last rows ∧
      (last.debt .first).principal = 0 ∧
      (Damages.DefaultInterest.installmentStarts (carInstallments rows) 15).map
        (fun day => (day,((carInterest rows day).accrued ⟨15,0⟩ ⟨15,0⟩).map Damages.DefaultInterest.Accrued.amount)) =
        [(12,.ok 60),(15,.ok 60)] := by
  refine ⟨_,_,.post rfl (by decide) rfl (.post rfl (by decide) rfl (.empty _)),rfl,rfl⟩

set_option smartUnfolding false in
set_option maxHeartbeats 1500000 in
theorem excused_day_inside_wire_episode :
    ∃ last rows, WireJournal carSales .sarbash ⟨15,0⟩ carTransfer.opening
      [carWire 15 .first 17000] last rows ∧
      let acc := carInterest rows
      let incident := {acc.incident with responsibleOn := fun d => if d = 13 then .excused else .liable}
      Damages.DefaultInterest.installmentStarts (carInstallments rows) 15 = [12] ∧
      incident.breachOn 13 = some 6000 ∧
      (({acc with incident}).accrued ⟨15,0⟩ ⟨15,0⟩).map
        (fun (v : Damages.DefaultInterest.Accrued) => (v.firstCharged,v.lastCharged,v.amount)) = .ok (some 12,some 15,240) := by
  refine ⟨_,_,.post rfl (by decide) rfl (.empty _),rfl,rfl,rfl⟩

private def carLossFile (rows : Side → List Delay.Entry) (interestPaid damagesPaid receiptDay netLoss : Nat) :
    Damages.File String String :=
  let acc := carInterest rows
  let receipt (id : String) (credit : Damages.Credit String) (amount : Nat) : Damages.Receipt String String :=
    ⟨acc.ref,id,acc.currency,⟨receiptDay,0⟩,⟨receiptDay,0⟩,credit,amount⟩
  let interest := receipt "проценты" .paidInterest395 interestPaid
  {
    ref := acc.ref, market := {place := "склад", currency := acc.currency},completeThrough := ⟨15,0⟩,
    heads := [⟨"потеря",⟨12,0⟩,.decided true ⟨12,0⟩,.actual (.established netLoss ⟨12,0⟩)⟩],
    receipts := [interest,receipt "убытки" .paidDamages damagesPaid,interest]}

private def carClaimsAfterPayments (rows : Side → List Delay.Entry) (interestPaid := 20) (damagesPaid := 190)
    (receiptDay := 15) (day := 15) (netLoss := 400) :=
  let acc := carInterest rows
  let file := carLossFile rows interestPaid damagesPaid receiptDay netLoss
  (acc.claims file ⟨day,0⟩ ⟨15,0⟩).map
    (fun (c : Damages.DefaultInterest.Claims String String) => (c.accrued.amount,c.interest,c.damages))

set_option smartUnfolding false in
set_option maxHeartbeats 2000000 in
theorem wire_loss_credit_example :
    ∃ last rows, WireJournal carSales .sarbash ⟨15,0⟩ carTransfer.opening
      [carWire 12 .first 4000,carWire 13 .second 3000,carWire 14 .first 5000] last rows ∧
      (last.debt .first).principal = 8000 ∧ carClaimsAfterPayments rows = .ok (260,.ok 190,.ok 0) := by
  refine ⟨_,_,.post rfl (by decide) rfl (.post rfl (by decide) rfl (.post rfl (by decide) rfl (.empty _))),rfl,rfl⟩

set_option smartUnfolding false in
set_option maxHeartbeats 3000000 in
theorem wire_loss_credit_designations :
    ∃ last rows, WireJournal carSales .sarbash ⟨15,0⟩ carTransfer.opening
      [carWire 12 .first 4000,carWire 13 .second 3000,carWire 14 .first 5000] last rows ∧
      carClaimsAfterPayments rows 210 0 = .ok (260,.ok 50,.ok 140) ∧
      carClaimsAfterPayments rows 100 110 = .ok (260,.ok 160,.ok 30) ∧
      carClaimsAfterPayments rows 0 210 = .ok (260,.ok 190,.ok 0) := by
  refine ⟨_,_,.post rfl (by decide) rfl (.post rfl (by decide) rfl (.post rfl (by decide) rfl (.empty _))),rfl,rfl,rfl⟩

set_option smartUnfolding false in
set_option maxHeartbeats 4000000 in
theorem wire_revalued_payments :
    ∃ last rows, WireJournal carSales .sarbash ⟨15,0⟩ carTransfer.opening
      [carWire 12 .first 4000,carWire 13 .second 3000,carWire 14 .first 5000] last rows ∧
      carClaimsAfterPayments rows 180 40 14 14 = .ok (180,.ok 0,.ok 180) ∧
      carClaimsAfterPayments rows 220 0 14 14 = .ok (180,.ok 0,.ok 180) ∧
      carClaimsAfterPayments rows 180 40 14 15 = .ok (260,.ok 80,.ok 100) ∧
      carClaimsAfterPayments rows 220 0 14 15 = .ok (260,.ok 40,.ok 140) ∧
      carClaimsAfterPayments rows 180 40 14 15 200 = .ok (260,.ok 40,.ok 0) := by
  refine ⟨_,_,.post rfl (by decide) rfl (.post rfl (by decide) rfl (.post rfl (by decide) rfl (.empty _))),?_⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private def carPaymentObservation (rows : Side → List Delay.Entry) (day pi : Nat) :
    Except (Damages.DefaultInterest.Issue String) DefaultInterestConsistency.PaymentObservation := do
  let (accrued,interest,damages) ← carClaimsAfterPayments rows pi (220-pi) 14 day
  return ⟨(accrued,400-accrued),(← interest,← damages)⟩

private def carPaymentRanges (rows : Side → List Delay.Entry) (laterInterest : Nat) := do
  let early ← carPaymentObservation rows 14 180
  let late ← carPaymentObservation rows 15 laterInterest
  return (DefaultInterestConsistency.interestPaymentRange 220 [early],
    DefaultInterestConsistency.interestPaymentRange 220 [late],
    DefaultInterestConsistency.interestPaymentRange 220 [early,late])

set_option smartUnfolding false in
set_option maxHeartbeats 4000000 in
theorem wire_shared_payment_designation :
    ∃ last rows, WireJournal carSales .sarbash ⟨15,0⟩ carTransfer.opening
      [carWire 12 .first 4000,carWire 13 .second 3000,carWire 14 .first 5000] last rows ∧
      carPaymentRanges rows 180 = .ok (some (180,220),some (180,180),some (180,180)) ∧
      carPaymentRanges rows 100 = .ok (some (180,220),some (100,100),none) := by
  exact ⟨_,_,.post rfl (by decide) rfl (.post rfl (by decide) rfl (.post rfl (by decide) rfl (.empty _))),rfl,rfl⟩

set_option smartUnfolding false in
set_option maxHeartbeats 4000000 in
theorem wire_observed_payment_range :
    ∃ last rows, WireJournal carSales .sarbash ⟨15,0⟩ carTransfer.opening
      [carWire 12 .first 4000,carWire 13 .second 3000,carWire 14 .first 5000] last rows ∧
      let observe := DefaultInterestConsistency.claimObservations (carInterest rows) (carLossFile rows 180 40 14 400)
      let range := DefaultInterestConsistency.interestPaymentRange 220
      (observe [(⟨14,0⟩,⟨15,0⟩),(⟨15,0⟩,⟨15,0⟩)]).map range = .ok (some (180,180)) ∧
      (observe [(⟨14,0⟩,⟨15,0⟩),(⟨16,0⟩,⟨16,0⟩)]).map range = .error .incomplete := by
  exact ⟨_,_,.post rfl (by decide) rfl (.post rfl (by decide) rfl (.post rfl (by decide) rfl (.empty _))),rfl,rfl⟩

private def carCreditorDelay (rows : Side → List Delay.Entry) (evidence : ClaimTransfer.Statutory.Evidence) :=
  let c : Delay.Case String String :=
    {schedule := Delay.Schedule.ofInstallments "А" "просрочка" (carInstallments rows) 12 ⟨15,0⟩}
  let yes := ClaimTransfer.Statutory.Evidence.decided true ⟨14,0⟩
  let barrier : Delay.Barrier String String := {
    ref := c.schedule.ref,id := "содействие",actor := carSales.seller,receivesAs := .creditor,
    part := ⟨4000,6000⟩,starts := ⟨14,0⟩,ends := some (⟨15,0⟩,yes),established := evidence,
    ground := .missingAct (.agreement "условия оплаты") yes yes,otherwiseAble := yes,preventsPerformance := yes}
  let account := ({c with barriers := [barrier]}).bindAccount (carInterest rows)
  (account.bind (fun a => a.accrued ⟨15,0⟩ ⟨15,0⟩)).map Damages.DefaultInterest.Accrued.amount

set_option smartUnfolding false in
set_option maxHeartbeats 1500000 in
theorem installment_interest_on_three_wires :
    ∃ last rows, WireJournal carSales .sarbash ⟨15,0⟩ carTransfer.opening
      [carWire 12 .first 4000,carWire 13 .second 3000,carWire 14 .first 5000] last rows ∧
      (carInterest rows).incident.breachOn 14 = some 6000 ∧
      (carInterest rows).incident.breachOn 15 = some 8000 ∧
      ((carInterest rows).accrued ⟨14,0⟩ ⟨15,0⟩).map Damages.DefaultInterest.Accrued.amount = .ok 180 ∧
      ((carInterest rows).accrued ⟨15,0⟩ ⟨15,0⟩).map Damages.DefaultInterest.Accrued.amount = .ok 260 := by
  refine ⟨_,_,.post rfl (by decide) rfl (.post rfl (by decide) rfl (.post rfl (by decide) rfl (.empty _))),?_⟩
  exact ⟨rfl,rfl,rfl,rfl⟩

set_option smartUnfolding false in
set_option maxHeartbeats 2500000 in
theorem installment_interest_with_barrier :
    ∃ last rows, WireJournal carSales .sarbash ⟨15,0⟩ carTransfer.opening
      [carWire 12 .first 4000,carWire 13 .second 3000,carWire 14 .first 5000] last rows ∧
      (last.debt .first).principal = 8000 ∧
      carCreditorDelay rows (.decided true ⟨14,0⟩) = .ok 240 ∧
      carCreditorDelay rows (.decided true ⟨16,0⟩) = .error (.responsibility 14) := by
  refine ⟨_,_,.post rfl (by decide) rfl (.post rfl (by decide) rfl (.post rfl (by decide) rfl (.empty _))),?_⟩
  exact ⟨rfl,rfl,rfl⟩

/-- Обработка в обратном порядке меняет то, какая часть раннего перевода
попала в цену. Конечную книгу в этом случае нельзя читать ретроспективно. -/
theorem reversed_wire_dates :
    let ws := [carWire 14 .first 5000,carWire 12 .first 4000]
    let key := priceKey carSales .first "цена"
    ∃ later rows prior entries, WireJournal carSales .sarbash ⟨14,0⟩ carTransfer.opening ws later rows ∧
      WireJournal carSales .sarbash ⟨12,0⟩ carTransfer.opening ws prior entries ∧
      (debtBook key "расчёт" ⟨1,0⟩ ⟨14,0⟩ 12000 (rows .first)).remaining key ⟨12,0⟩ ⟨14,0⟩ =
        .ok 8000 ∧ (prior.debt .first).principal = 12000 := by
  refine ⟨_,_,_,_,.post rfl (by decide) rfl (.post rfl (by decide) rfl (.empty _)),
    .skip ⟨some 14,rfl,?_⟩ (.post rfl (by decide) rfl (.empty _)),rfl,rfl⟩
  intro d eq
  cases Option.some.inj eq
  decide

end BankTransfer

end Obligations.Audit.PaymentHistoryConsistency
