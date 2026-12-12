import Audit.PaymentDischargeConsistency
import Audit.SetoffOrderRealizability

namespace Obligations.Audit.PaymentSetoffHistory
open Consistency Discharge PaymentAllocation
open Surety (Moment)

/-- Три самостоятельных требования: два долга плательщика и его встречное требование. -/
private def first : Target String Nat := ⟨"поставка","цена",1,2⟩
private def second : Target String Nat := ⟨"подряд","цена",1,2⟩
private def counter : Target String Nat := ⟨"аванс","возврат",2,1⟩
private def t (n : Nat) : Moment := ⟨n,0⟩
private def duty (k : Target String Nat) (n : Nat) (payments : List Delay.Entry) : Duty String Nat :=
  ⟨{schedule := ⟨⟨k.contract,k.duty,"срок",k.debtor,k.creditor,t 1⟩,t 0,n,[⟨t 1,n⟩],payments,t 8⟩},true⟩
private def book (a b : List Delay.Entry) : Book String Nat :=
  {duties := [duty first 5 a,duty second 7 b,duty counter 3 []]}
private def notice : Setoff.Notice Nat := {
  id := "зачёт по поставке", declarant := 1, recipient := 2, delivery := .received 4
  active := ⟨counter,.money "рубль",.dated [⟨t 1,3⟩],.whole,.ordinary,.decided false (t 0)⟩
  passive := ⟨first,.money "рубль",.dated [⟨t 1,5⟩],.whole,.ordinary,.decided false (t 0)⟩ }

inductive Timing where | before | concurrent | after
private def day : Timing → Nat | .before => 2 | .concurrent => 4 | .after => 6

structure Balances where
  firstDebt : Nat
  secondDebt : Nat
  counterDebt : Nat
  applied : Nat
  unapplied : Nat
  deriving DecidableEq

private abbrev Problem := Sum (Damages.Issue String) Unresolved

private def observe (r : Setoff.Result Nat) (unused : Nat) : Except Problem Balances := do
  return ⟨← (r.remaining first (t 8)).mapError Sum.inl,
    ← (r.remaining second (t 8)).mapError Sum.inl,
    ← (r.remaining counter (t 8)).mapError Sum.inl,r.applied notice.id,unused⟩

private def calculation (when : Timing) (designated repeatNotice : Bool) : Except Problem Balances := do
  let stamp := t (day when)
  -- При совпадении моментов очередность ещё не установлена. Проводим платёж
  -- на исходной книге; проверка зачёта затем сопоставит обе очередности.
  let prior := match when with | .after => [notice] | _ => []
  let before ← (Setoff.evaluate (book [] []) prior stamp).mapError Sum.inl
  let a ← (before.remaining first stamp).mapError Sum.inl
  let b ← (before.remaining second stamp).mapError Sum.inl
  let order := if designated then Order.only .first else .firstThen .first
  let payment ← (order.credit ⟨a,b⟩ 8).mapError Sum.inr
  let posted := book [⟨stamp,payment.shares.first⟩] [⟨stamp,payment.shares.second⟩]
  let r ← (Setoff.evaluate posted [notice] (t 8)).mapError Sum.inl
  if repeatNotice then
    let again ← (Setoff.evaluate r.book [notice,notice] (t 8)).mapError Sum.inl
    return ← observe again payment.unapplied
  observe r payment.unapplied

private def expected : Timing → Bool → Except Problem Balances
  | .before,true => .ok ⟨0,7,3,0,3⟩
  | .before,false => .ok ⟨0,4,3,0,0⟩
  | .after,true => .ok ⟨0,7,0,3,6⟩
  | .after,false => .ok ⟨0,1,0,3,0⟩
  | .concurrent,_ => .error (.inl .chronology)

theorem ordered_effects (when : Timing) (designated repeated : Bool) :
    calculation when designated repeated = expected when designated := by
  cases when <;> cases designated <;> cases repeated <;> rfl

/-- Общая числовая проверка двух последовательных операций. Лимит зачёта
включён в доступную встречную сумму; активное требование при этом может
быть больше установленного заявителем лимита. -/
private def available (balance counterDebt limit : Nat) := min balance (min counterDebt limit)

private def reduce (b : Amounts) (counterDebt limit : Nat) : Amounts :=
  ⟨b.first - available b.first counterDebt limit,b.second⟩

private def bookAmounts (b : Amounts) (counterDebt limit cash : Nat) (o : Order) (prior : Bool) :
    Except Unresolved Balances := do
  let before := if prior then reduce b counterDebt limit else b
  let d ← o.credit before cash
  let firstLeft := before.first - d.shares.first
  let offset := available (if prior then b.first else firstLeft) counterDebt limit
  return ⟨if prior then firstLeft else firstLeft-offset,b.second-d.shares.second,
    counterDebt-offset,offset,d.unapplied⟩

theorem no_double_count (b : Amounts) (counterDebt limit cash : Nat) (o : Order) (prior : Bool)
    (out : Balances) (run : bookAmounts b counterDebt limit cash o prior = .ok out) :
    out.firstDebt + out.secondDebt + (cash - out.unapplied) + out.applied = b.total ∧
    out.counterDebt + out.applied = counterDebt ∧ out.applied ≤ limit ∧ out.unapplied ≤ cash := by
  let before := if prior then reduce b counterDebt limit else b
  cases h : o.credit before cash with
  | error err =>
    dsimp only [before] at h
    simp [bookAmounts,h,bind,Except.bind] at run
  | ok d =>
    have paid := d.accountedFor
    have capA := d.withinFirst
    have capB := d.withinSecond
    change (do
      let p ← o.credit before cash
      let left := before.first - p.shares.first
      let used := available (if prior then b.first else left) counterDebt limit
      pure (Balances.mk (if prior then left else left-used) (b.second-p.shares.second)
        (counterDebt-used) used p.unapplied)) = .ok out at run
    rw [h] at run
    simp only [pure,Except.pure,bind,Except.bind,Except.ok.injEq] at run
    subst out
    cases prior <;> simp [before,reduce,available,Amounts.total] at * <;> omega

private def independent (when : Timing) (designated : Bool) : Except Problem Balances :=
  let order := if designated then Order.only .first else .firstThen .first
  match when with
  | .concurrent => .error (.inl .chronology)
  | .before => (bookAmounts ⟨5,7⟩ 3 3 8 order false).mapError Sum.inr
  | .after => (bookAmounts ⟨5,7⟩ 3 3 8 order true).mapError Sum.inr

inductive Rule where | allocation | posting (repeatNotice : Bool)

private def accounted (b : Balances) : Prop :=
  b.firstDebt + b.secondDebt + (8 - b.unapplied) + b.applied = 12 ∧
  b.counterDebt + b.applied = 3 ∧ b.unapplied ≤ 8

def model : Model (Timing × Bool) Unit Rule Unit (Except Problem Balances) (Except Problem Balances) where
  admissible a := a.cut = t 8 ∧ a.knownThrough = t 8
  possible a out := out = expected a.history.1 a.history.2 ∧
    match out with
    | .ok b => accounted b
    | .error e => a.history.1 = .concurrent ∧ e = .inl .chronology
  derives a rule _ v := v = match rule with
    | .allocation => independent a.history.1 a.history.2
    | .posting repeated => calculation a.history.1 a.history.2 repeated
  satisfies out _ v := v = out
  gap _ _ := False

theorem payment_setoff_realizable : JointlyRealizable model := by
  intro a _
  refine ⟨_,⟨rfl,?_⟩,?_⟩
  · cases h : a.history.1 <;> cases k : a.history.2 <;> simp [expected,accounted,h,k]
  · intro rule _ v law
    cases rule with
    | allocation =>
      apply law.trans
      cases a.history.1 <;> cases a.history.2 <;> rfl
    | posting repeated => exact law.trans (ordered_effects _ _ repeated)

/-- Первый заявитель прекращает среднюю единицу каждого долга. Второй
заявитель меняет стороны местами и указывает требования целиком. -/
private def middle := {notice with
  active := {notice.active with extent := .part ⟨1,2⟩}
  passive := {notice.passive with extent := .part ⟨2,3⟩}}
private def reverseNotice := {notice with
  id := "встречное заявление",declarant := 2,recipient := 1
  active := notice.passive,passive := notice.active,delivery := .received 6}

private def reverseResult (separate reverseInput : Bool) :
    Except (Damages.Issue String) (List (Nat × Nat × Nat) × Nat × Nat × Nat) := do
  let base := book [] []
  let previous ← Setoff.evaluate base [middle] (t 8)
  let r ← if separate then Setoff.evaluate previous.book [reverseNotice] (t 8) else
    Setoff.evaluate base (if reverseInput then [reverseNotice,middle] else [middle,reverseNotice]) (t 8)
  return ((r.entries.filter (·.declaration == reverseNotice.id)).map
    (fun m => (m.activeStart,m.passiveStart,m.units)),← r.remaining first (t 8),
    ← r.remaining counter (t 8),← r.remaining second (t 8))

theorem reverse_notice_preserves_middle (separate reverseInput : Bool) :
    reverseResult separate reverseInput = .ok ([(0,0,1),(1,2,1)],2,0,7) := by
  cases separate <;> cases reverseInput <;> rfl

/-- Все способы расположить три различных заявления во входной книге. -/
inductive TripleOrder where | abc | acb | bac | bca | cab | cba

private def TripleOrder.arrange (order : TripleOrder) (a b c : α) : List α :=
  match order with
  | .abc => [a,b,c] | .acb => [a,c,b] | .bac => [b,a,c]
  | .bca => [b,c,a] | .cab => [c,a,b] | .cba => [c,b,a]

private def singleUnit (id : String) (active passive : Nat) : Setoff.Notice Nat :=
  {notice with
    id,active := {notice.active with extent := .part ⟨active,active+1⟩},
    passive := {notice.passive with extent := .part ⟨passive,passive+1⟩}}

/-- Ожидаемые проводки рассчитаны непосредственно по указанным в заявлениях
единицам; все три доставлены в день 4 и действуют с дня 1. -/
private def expectedUnit (id : String) (a p : Nat) : Setoff.Match :=
  ⟨id,t 1,t 4,a,p,1,(first.contract,first.duty)⟩

private def expectedRows (m : Setoff.Match) : List (Record String Nat) :=
  let key := "зачёт/" ++ toString m.declaration.length ++ "/" ++ m.declaration ++ "/0"
  let row := fun k part => Record.mk k key (t 1) (.part part) (.decided true (t 8)) (.setoff m.declaration)
  [row counter m.activePart,row first m.passivePart]

private def tripleNotices (order : TripleOrder) (overlap : Bool) :=
  order.arrange (singleUnit "A" 0 0) (singleUnit "B" 1 2) (singleUnit "C" (if overlap then 1 else 2) 4)

private def tripleOutcome (order : TripleOrder) (overlap : Bool) :
    Except (Damages.Issue String) (Bool × Bool × Nat × Nat × Nat) := do
  let r ← Setoff.evaluate (book [] []) (tripleNotices order overlap) (t 8)
  let expectedMatches := [expectedUnit "A" 0 0,expectedUnit "B" 1 2,expectedUnit "C" 2 4]
  return (Setoff.samePostings r.entries expectedMatches,Setoff.samePostings r.book.records (expectedMatches.bind expectedRows),
    ← r.remaining first (t 8),← r.remaining counter (t 8),← r.remaining second (t 8))

set_option maxHeartbeats 1500000 in
theorem three_concurrent_orders (order : TripleOrder) (overlap : Bool) :
    tripleOutcome order overlap = if overlap then .error .chronology else .ok (true,true,2,0,7) := by
  cases overlap <;> cases order <;> rfl

theorem independent_triple_verified :
    SetoffOrderAgreement.checkEvaluation (book [] []) (tripleNotices .abc false) (t 8) = .ok true := by rfl

private def projected (entries : List Setoff.Match) : Setoff.Result Nat :=
  ⟨t 8,{book [] [] with records := entries.bind expectedRows},entries⟩

private def contestedBalances (r : Setoff.Result Nat) : Except (Damages.Issue String) (Nat × Nat × Nat × Nat) := do
  return (← r.remaining first (t 8) (.part ⟨2,3⟩),← r.remaining first (t 8) (.part ⟨4,5⟩),
    ← r.remaining first (t 8),← r.remaining counter (t 8))

private def conflictingStageOrders : Except (Damages.Issue String) (Bool × Bool × Bool) := do
  let ns := tripleNotices .abc true
  let stages := Setoff.byDecision (← Setoff.noticeStages (book [] []) ns (t 8))
  let a := expectedUnit "A" 0 0
  let winner (m : Setoff.Match) (left right : Nat) := Setoff.stageOrderSatisfies (book [] []) ns (t 8) fun r =>
    (projected [a,m]).agreesOnPostings r && match contestedBalances r with
      | .ok v => v == (left,right,3,1)
      | .error _ => false
  let winsB := winner (expectedUnit "B" 1 2) 0 1
  let winsC := winner (expectedUnit "C" 1 4) 1 0
  let every := SetoffOrderAgreement.allStageOrders stages
  return (every (fun order => winsB order || winsC order),
    !(every (fun order => !winsB order)),!(every (fun order => !winsC order)))

set_option maxHeartbeats 1500000 in
/-- При конкуренции за единицу 1 достижимы оба исхода. Они оставляют
открытыми разные единицы пассивного требования, хотя зачтённые суммы равны. -/
theorem competing_triple_has_two_books : conflictingStageOrders = .ok (true,true,true) := by rfl

private def tripleAssessment (overlap : Bool) : Assessment (SetoffOrderRealizability.File Nat) Unit :=
  ⟨⟨book [] [],tripleNotices .abc overlap⟩,t 8,t 8,()⟩

private def balanceAt (cut : Moment) (r : Setoff.Result Nat) (extent : Extent) :=
  r.remaining first cut extent

private def orderBalanceModel (overlap : Bool) (otherClaims : List Extent) :=
  SetoffOrderRealizability.model (fun a => a = tripleAssessment overlap) (.whole :: otherClaims) balanceAt

private theorem balances_joint_iff (file : Assessment (SetoffOrderRealizability.File Nat) Unit)
    (otherClaims : List Extent) :
    JointlyRealizable (SetoffOrderRealizability.model (fun a => a = file) (.whole :: otherClaims) balanceAt) ↔
      SetoffOrderRealizability.check file (.whole :: otherClaims) balanceAt = true := by
  rw [SetoffOrderRealizability.joint_iff_all_checks]
  simp

/-- Общая сумма одного долга допускает единый ответ даже при конкуренции.
Наблюдение спорной единицы обнаруживает различие исходов. -/
theorem whole_balance_joint_for_competing :
    JointlyRealizable (orderBalanceModel true []) := (balances_joint_iff _ _).mpr (by rfl)

theorem part_balance_not_joint_for_competing :
    ¬ JointlyRealizable (orderBalanceModel true [.part ⟨2,3⟩,.part ⟨4,5⟩]) := by
  unfold orderBalanceModel
  rw [balances_joint_iff]
  decide

theorem part_balances_joint_for_independent :
    JointlyRealizable (orderBalanceModel false [.part ⟨2,3⟩,.part ⟨4,5⟩]) :=
  (balances_joint_iff _ _).mpr (by rfl)

theorem one_contested_unit_prevents_joint (claims : List Extent) (unit : Extent.part ⟨2,3⟩ ∈ claims) :
    ¬ JointlyRealizable (orderBalanceModel true claims) := by
  intro joint
  have includes (c : Extent) (mem : c ∈ [Extent.whole,.part ⟨2,3⟩]) : c ∈ Extent.whole :: claims := by
    rcases List.mem_cons.mp mem with rfl | tail
    · exact .head _
    · rcases List.mem_cons.mp tail with rfl | empty
      · exact .tail _ unit
      · cases empty
  have one := SetoffOrderRealizability.joint_restrict (fun a => a = tripleAssessment true)
    [Extent.whole,.part ⟨2,3⟩] (Extent.whole :: claims) balanceAt includes joint
  have no : SetoffOrderRealizability.check (tripleAssessment true) [.whole,.part ⟨2,3⟩] balanceAt = false := by rfl
  have yes := (balances_joint_iff (tripleAssessment true) [.part ⟨2,3⟩]).mp one
  exact Bool.noConfusion (no.symm.trans yes)

/-- Последний из двух конкурирующих документов поступил в следующий момент
того же дня. Независимое заявление A по-прежнему одновременно с первым. -/
private def resolvedAssessment (bFirst : Bool) : Assessment (SetoffOrderRealizability.File Nat) Unit :=
  let a := singleUnit "A" 0 0
  let b := {(singleUnit "B" 1 2) with orderInDay := if bFirst then 0 else 1}
  let c := {(singleUnit "C" 1 4) with orderInDay := if bFirst then 1 else 0}
  ⟨⟨book [] [],[a,b,c]⟩,t 8,t 8,()⟩

theorem established_priority_joint (bFirst : Bool) :
    JointlyRealizable (SetoffOrderRealizability.model (fun a => a = resolvedAssessment bFirst)
      [.whole,.part ⟨2,3⟩,.part ⟨4,5⟩] balanceAt) := by
  apply (balances_joint_iff _ _).mpr
  cases bFirst <;> rfl

theorem established_priority_balances (bFirst : Bool) :
    let a := resolvedAssessment bFirst
    ((Setoff.evaluate a.history.book a.history.notices a.knownThrough).bind contestedBalances) =
      .ok (if bFirst then (0,1,3,1) else (1,0,3,1)) := by
  cases bFirst <;> rfl

end Obligations.Audit.PaymentSetoffHistory
