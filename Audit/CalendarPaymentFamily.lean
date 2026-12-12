import Audit.PaymentDirectionConsistency
import Audit.Paragraphs

namespace Obligations.Audit.CalendarPaymentFamily
open Consistency PerformanceTerm PaymentAllocation PaymentConsistency DatedPaymentConsistency
open PaymentDischargeConsistency Paragraphs

private def window (c : Case) (p : Period) : Window :=
  (Allowance.calendarDays p.count p.positive).window c.calendar p.date

private theorem correct (c : Case) (p : Period) :
    c.calendar.validDaysAfterDate p.date p.count (window c p) :=
  ⟨rfl,c.calendar.firstOpenAtOrAfter _⟩

def receipt (day : Nat) : Projection Case Unit History Unit :=
  ⟨fun c => ⟨c.balances,c.paid,datedOrder (window c c.first).last (window c c.second).last
    c.firstSecurity c.secondSecurity day c.direction⟩,id⟩

def allocation (day : Nat) : Projection Case Unit History Unit :=
  ⟨fun c => forDistribution.facts ((receipt day).facts c),id⟩

/-- Параграф о календарном сроке распределяет только зачисляемую сумму.
В исходной истории сохраняется полная сумма квитанции. -/
def calendarInput (day : Nat) : Projection Case Unit Case Unit :=
  ⟨fun c => {c with paid := ((allocation day).facts c).paid},id⟩

inductive Section where | calendar | allocation | discharge

abbrev Ledger := Amounts × (Account → Nat)

def parts (day : Nat) : Section → Family.Part Case Unit Ledger
  | .calendar => Family.part datedPayment (calendarInput day) Prod.fst
  | .allocation => Family.part distribution (allocation day) Prod.fst
  | .discharge => Family.part settlement (receipt day) Prod.snd

def paragraph : Section → Paragraph
  | .calendar => ⟨.performance,7⟩
  | .allocation => ⟨.performance,14⟩
  | .discharge => ⟨.termination,1⟩

theorem registered (day : Nat) (i : Section) :
    Specializes (parts day i).localModel (entry (paragraph i)).statement := by
  cases i <;> exact .direct

private theorem calendar_witness (a : Assessment Case Unit) (s : Amounts)
    (w : Composition.Witness distribution (allocation a.cut.day a) s) :
    Composition.Witness datedPayment (calendarInput a.cut.day a) s := by
  let c := a.history
  let x := window c c.first
  let y := window c c.second
  refine ⟨⟨x,y,correct c c.first,correct c c.second,w.1⟩,?_⟩
  intro n side sum claim
  obtain ⟨u,v,hu,hv,recorded⟩ := claim
  have ex := daysAfterDate_compatible c.calendar c.first.date c.first.count u x hu (correct c c.first)
  have ey := daysAfterDate_compatible c.calendar c.second.date c.second.count v y hv (correct c c.second)
  cases ex
  cases ey
  exact w.2 n side sum recorded

def family (day : Nat) := Family.model (parts day)
  (fun a => a.cut.day = day ∧ settlement.admissible (receipt day a))
  (fun a o => reconciled (receipt day a) o.1 o.2)

theorem outcome_exact (a : Assessment Case Unit) (o : Ledger) :
    Composition.Witness (family a.cut.day) a o ↔
      Composition.Witness combined (receipt a.cut.day a) o := by
  rw [family,Family.witness_iff,combined,Composition.witness_iff]
  constructor
  · rintro ⟨ok,all⟩
    exact ⟨all .allocation trivial,all .discharge trivial,ok⟩
  · rintro ⟨dist,settled,ok⟩
    refine ⟨ok,fun i _ => ?_⟩
    cases i with
    | calendar => exact calendar_witness a o.1 dist
    | allocation => exact dist
    | discharge => exact settled

theorem jointly_realizable (day : Nat) : JointlyRealizable (family day) := by
  rintro a ⟨rfl,valid⟩
  obtain ⟨o,w⟩ := allocation_and_settlement_joint _ ((combined_admissible _).mpr valid)
  exact ⟨o,(outcome_exact ..).mpr w⟩

theorem local_admissible (day : Nat) (a : Assessment Case Unit)
    (h : (family day).admissible a) (i : Section) :
    (parts day i).localModel.admissible ((parts day i).inputs a) := by
  obtain ⟨rfl,valid⟩ := h
  cases i with
  | allocation => exact valid
  | discharge => exact valid
  | calendar =>
    refine ⟨valid.1,?_⟩
    intro x y hx hy
    let c := a.history
    have ex := daysAfterDate_compatible c.calendar c.first.date c.first.count x _
      hx (correct c c.first)
    have ey := daysAfterDate_compatible c.calendar c.second.date c.second.count y _
      hy (correct c c.second)
    cases ex
    cases ey
    exact valid.2

def post (a : Assessment Case Unit) : Except Unresolved Ledger :=
  let h := (receipt a.cut.day a).history
  (h.order.credit h.balances h.paid).map fun d => (d.shares,executed h d)

/-- Успешная проводка точно воспроизводит исход трёх параграфов, включая
свободный остаток. Представимость долей не предполагается заранее. -/
theorem post_exact (a : Assessment Case Unit) (clock : a.knownThrough.before a.cut = false)
    (o : Ledger) : post a = .ok o ↔ Composition.Witness (family a.cut.day) a o := by
  rw [outcome_exact]
  let atReceipt := receipt a.cut.day a
  let h := atReceipt.history
  have good (s : Amounts) (allowed : h.order.Allows h.balances ((allocation a.cut.day a).history.paid) s) :
      settlement.admissible atReceipt := ⟨clock,PaymentDirectionConsistency.feasible_of_allows allowed⟩
  change (h.order.credit h.balances h.paid).map _ = .ok o ↔ _
  constructor
  · intro result
    cases run : h.order.credit h.balances h.paid with
    | error e => simp [run,Except.map] at result
    | ok d =>
      simp [run,Except.map] at result
      exact result ▸ posted_witness atReceipt (PaymentDirectionConsistency.admissible_of_credit atReceipt clock d run) d run
  · intro w
    have valid := good o.1 w.1.1
    obtain ⟨d,run,_,_⟩ := credit_exists h.order h.balances h.paid valid.2
    have same := combined_outcome_unique atReceipt (posted_witness atReceipt valid d run).1 w.1
    simp [run,Except.map,same]

theorem admissible_iff_outcome (a : Assessment Case Unit)
    (clock : a.knownThrough.before a.cut = false) :
    (family a.cut.day).admissible a ↔ ∃ o, Composition.Witness (family a.cut.day) a o := by
  constructor
  · exact jointly_realizable _ a
  · rintro ⟨o,w⟩
    have allowed := ((outcome_exact ..).mp w).1.1
    exact ⟨rfl,clock,PaymentDirectionConsistency.feasible_of_allows allowed⟩

theorem outcome_unique (a : Assessment Case Unit) {x y : Ledger}
    (hx : Composition.Witness (family a.cut.day) a x)
    (hy : Composition.Witness (family a.cut.day) a y) : x = y :=
  combined_outcome_unique _ ((outcome_exact ..).mp hx).1 ((outcome_exact ..).mp hy).1

/-- Если две версии календаря дают те же конечные дни обоих сроков,
различия в прочих закрытых днях сохраняют все совместные исходы. -/
theorem calendar_agreement (a : Assessment Case Unit) (cal : Calendar)
    (first : cal.lastDay (a.history.first.date + a.history.first.count) =
      a.history.calendar.lastDay (a.history.first.date + a.history.first.count))
    (second : cal.lastDay (a.history.second.date + a.history.second.count) =
      a.history.calendar.lastDay (a.history.second.date + a.history.second.count))
    (o : Ledger) :
    let b := {a with history := {a.history with calendar := cal}}
    Composition.Witness (family b.cut.day) b o ↔ Composition.Witness (family a.cut.day) a o := by
  intro b
  rw [outcome_exact,outcome_exact]
  have inputs : receipt b.cut.day b = receipt a.cut.day a := by
    simp [b,receipt,window,Projection.apply,Allowance.window,Window.extendEnd,first,second]
  rw [inputs]

/-- Математическая смена единицы учёта. Календарь и назначение платежа
берутся из исходного дела. -/
def subdivide (a : Assessment Case Unit) (k : Nat) : Assessment Case Unit :=
  let b := a.history.balances
  {a with history := {a.history with balances := ⟨k*b.first,k*b.second⟩,paid := k*a.history.paid}}

private theorem scaled_total (a : Assessment Case Unit) (k : Nat) :
    (subdivide a k).history.balances.total = k*a.history.balances.total := (Nat.mul_add ..).symm

def scaleAmounts (k : Nat) (x : Amounts) : Amounts := ⟨k*x.first,k*x.second⟩

private theorem scale_allowed (k : Nat) {order : Order} (law : order.Allows b paid shares) :
    order.Allows (scaleAmounts k b) (k*paid) (scaleAmounts k shares) := by
  obtain ⟨first,second,total,rule⟩ := law
  refine ⟨Nat.mul_le_mul_left k first,Nat.mul_le_mul_left k second,?_,?_⟩
  · change k*shares.first + k*shares.second = k*paid
    rw [← Nat.mul_add,← total]; rfl
  · cases order with
    | only side => cases side <;> simp_all [scaleAmounts]
    | firstThen side => cases side <;> simp_all [scaleAmounts,Nat.mul_min_mul_left]
    | proportional =>
      change shares.first*b.second = shares.second*b.first at rule
      change k*shares.first*(k*b.second) = k*shares.second*(k*b.first)
      calc
        _ = k*k*(shares.first*b.second) := by ac_rfl
        _ = k*k*(shares.second*b.first) := by rw [rule]
        _ = _ := by ac_rfl

theorem subdivision_preserves (a : Assessment Case Unit) (clock : a.knownThrough.before a.cut = false)
    (w : Composition.Witness (family a.cut.day) a o) (k : Nat) :
    Composition.Witness (family a.cut.day) (subdivide a k) (scaleAmounts k o.1,fun key => k*o.2 key) := by
  let h := (receipt a.cut.day a).history
  let refined := subdivide a k
  let b := scaleAmounts k h.balances
  let paid := min h.paid (room h.order h.balances)
  have old := ((outcome_exact ..).mp w).1.1
  change h.order.Allows h.balances paid o.1 at old
  have capacity : room h.order b = k*room h.order h.balances := by
    cases ord : h.order with
    | only side => cases side <;> rfl
    | firstThen | proportional => exact (Nat.mul_add ..).symm
  have usable : min (k*h.paid) (room h.order b) = k*paid := by rw [capacity,Nat.mul_min_mul_left]
  have allowed := scale_allowed k old
  rw [← usable] at allowed
  obtain ⟨d,run,_,actual⟩ := credit_exists _ _ _ (PaymentDirectionConsistency.feasible_of_allows allowed)
  have same := Order.shares_unique _ _ _ _ _ actual allowed
  let data := (receipt refined.cut.day refined).history
  have computed : post refined = .ok (d.shares,executed data d) := by
    change (h.order.credit b (k*h.paid)).map _ = _
    rw [run]; rfl
  have witness := (post_exact refined clock _).mp computed
  have due := w.1.1.1
  have newDue := witness.1.1.1
  have excess := w.1.1.2
  have newExcess := witness.1.1.2
  have sameOut : executed data d = fun key => k*o.2 key := by
    funext key
    cases key with
    | debt side =>
      have orig := congrArg (k*·) (due side)
      have next := newDue side
      dsimp only at orig
      rw [Nat.mul_add] at orig
      cases side with
      | first =>
        change executed data d (.debt .first) + d.shares.first = k*h.balances.first at next
        change k*o.2 (.debt .first) + k*o.1.first = k*h.balances.first at orig
        rw [same] at next
        exact Nat.add_right_cancel (next.trans orig.symm)
      | second =>
        change executed data d (.debt .second) + d.shares.second = k*h.balances.second at next
        change k*o.2 (.debt .second) + k*o.1.second = k*h.balances.second at orig
        rw [same] at next
        exact Nat.add_right_cancel (next.trans orig.symm)
    | unapplied =>
      have orig := congrArg (k*·) excess
      dsimp only at orig
      rw [Nat.mul_add] at orig
      change executed data d .unapplied + d.shares.total = k*h.paid at newExcess
      rw [same] at newExcess
      change executed data d .unapplied + (k*o.1.first+k*o.1.second) = _ at newExcess
      rw [← Nat.mul_add] at newExcess
      change k*o.2 .unapplied + k*(o.1.first+o.1.second) = k*h.paid at orig
      omega
  rw [sameOut,same] at witness
  exact witness

theorem subdivision_exact (a : Assessment Case Unit) (clock : a.knownThrough.before a.cut = false)
    (proportional : (receipt a.cut.day a).history.order = .proportional) (k : Nat) (positive : 0 < k) :
    let b := a.history.balances
    let used := min a.history.paid b.total
    let refined := subdivide a k
    (∃ o, Composition.Witness (family refined.cut.day) refined o) ↔
      b.total ∣ k*used*b.first ∧ b.total ∣ k*used*b.second := by
  intro b used refined
  rw [← admissible_iff_outcome refined clock]
  have source : receipt refined.cut.day refined =
      (⟨⟨refined.history.balances,refined.history.paid,.proportional⟩,refined.cut,refined.knownThrough,()⟩ :
        Assessment History Unit) := by
    exact congrArg (fun order => (⟨⟨refined.history.balances,refined.history.paid,order⟩,refined.cut,
      refined.knownThrough,()⟩ : Assessment History Unit)) proportional
  change (refined.cut.day = refined.cut.day ∧ settlement.admissible (receipt refined.cut.day refined)) ↔ _
  rw [source]
  change ( _ ∧ refined.knownThrough.before refined.cut = false ∧
    min refined.history.paid refined.history.balances.total ≤ refined.history.balances.total ∧
    refined.history.balances.total ∣ min refined.history.paid refined.history.balances.total * refined.history.balances.first ∧
    refined.history.balances.total ∣ min refined.history.paid refined.history.balances.total * refined.history.balances.second) ↔ _
  simp only [show refined.knownThrough.before refined.cut = false from clock,Nat.min_le_right,true_and]
  rw [scaled_total]
  change (k*b.total ∣ min (k*a.history.paid) (k*b.total)*(k*b.first) ∧
    k*b.total ∣ min (k*a.history.paid) (k*b.total)*(k*b.second)) ↔ _
  rw [Nat.mul_min_mul_left]
  have cancel (x : Nat) : k*b.total ∣ k*used*(k*x) ↔ b.total ∣ k*used*x := by
    rw [show k*used*(k*x) = k*(k*used*x) by ac_rfl]
    exact ⟨Nat.dvd_of_mul_dvd_mul_left positive,Nat.mul_dvd_mul_left k⟩
  exact and_congr (cancel _) (cancel _)

/-- Для пропорционального распределения достаточно подразделить единицу
на число частей, равное общему положительному остатку. Точность округления
или возможность платить такими частями из этого не следуют. -/
theorem proportional_subdivision (a : Assessment Case Unit) (clock : a.knownThrough.before a.cut = false)
    (proportional : (receipt a.cut.day a).history.order = .proportional)
    (positive : 0 < a.history.balances.total) :
    let b := a.history.balances
    let used := min a.history.paid b.total
    let refined := subdivide a b.total
    ∃ o, Composition.Witness (family refined.cut.day) refined o ∧
      o.1 = ⟨used*b.first,used*b.second⟩ ∧ o.2 .unapplied = b.total*(a.history.paid-used) ∧
      0 < b.total := by
  intro b used refined
  let k := b.total
  let shares : Amounts := ⟨used*b.first,used*b.second⟩
  have cap : used ≤ k := Nat.min_le_right ..
  have allowed : Order.proportional.Allows refined.history.balances (k*used) shares := by
    refine ⟨Nat.mul_le_mul_right _ cap,Nat.mul_le_mul_right _ cap,?_,?_⟩
    · change used*b.first + used*b.second = k*used
      rw [← Nat.mul_add,Nat.mul_comm]; rfl
    · change used*b.first*(k*b.second) = used*b.second*(k*b.first)
      ac_rfl
  have amount : min refined.history.paid refined.history.balances.total = k*used := by
    rw [scaled_total]
    exact Nat.mul_min_mul_left ..
  have fit := PaymentDirectionConsistency.feasible_of_allows allowed
  rw [← amount] at fit
  obtain ⟨d,run,remaining,law⟩ := credit_exists .proportional refined.history.balances refined.history.paid fit
  change Order.proportional.Allows _ (min refined.history.paid refined.history.balances.total) _ at law
  rw [amount] at law
  have same := Order.shares_unique _ _ _ _ _ law allowed
  have ord : (receipt refined.cut.day refined).history.order = .proportional := proportional
  let h := (receipt refined.cut.day refined).history
  refine ⟨(d.shares,executed h d),(post_exact refined clock _).mp ?_,same,?_,positive⟩
  · unfold post
    simp only [ord]
    change (Order.proportional.credit refined.history.balances refined.history.paid).map _ = _
    rw [run]; rfl
  · change d.unapplied = _
    change d.unapplied = refined.history.paid - min refined.history.paid refined.history.balances.total at remaining
    rw [remaining,amount,Nat.mul_sub_left_distrib]
    rfl

/-- На одном календарном платеже всех предусмотренных очередностей хватает
конечного положительного уточнения учётной единицы. -/
theorem exists_subdivision (a : Assessment Case Unit) (clock : a.knownThrough.before a.cut = false) :
    ∃ k, 0 < k ∧ ∃ o, Composition.Witness (family a.cut.day) (subdivide a k) o := by
  let h := (receipt a.cut.day a).history
  by_cases needs : h.order = .proportional ∧ 0 < h.balances.total
  · obtain ⟨o,w,_⟩ := proportional_subdivision a clock needs.1 needs.2
    exact ⟨h.balances.total,needs.2,o,w⟩
  have fit : History.feasible ⟨h.balances,min h.paid (room h.order h.balances),h.order⟩ := by
    cases ord : h.order with
    | proportional =>
      have zero : h.balances.total = 0 := by
        have nonpos : ¬ 0 < h.balances.total := fun pos => needs ⟨ord,pos⟩
        omega
      simp [History.feasible,room,zero]
    | firstThen _ => simp [History.feasible,room,Nat.min_le_right]
    | only side =>
      cases side <;> simp [History.feasible,room,Amounts.total] <;> omega
  obtain ⟨d,run,_⟩ := credit_exists _ _ _ fit
  have computed : post a = .ok (d.shares,executed h d) := by
    unfold post; change (h.order.credit h.balances h.paid).map _ = _
    rw [run]; rfl
  exact ⟨1,by decide,_,subdivision_preserves a clock ((post_exact a clock _).mp computed) 1⟩

private def exampleFile (closed : List Nat) (paid : Nat) (direction : Direction Side) :
    Assessment Case Unit :=
  ⟨⟨⟨closed⟩,⟨10,1,by decide⟩,⟨10,2,by decide⟩,.unsecured,.unsecured,direction,⟨100,100⟩,paid⟩,
    ⟨12,0⟩,⟨12,0⟩,()⟩

private def summary (a : Assessment Case Unit) :=
  (post a).map fun (s,out) => (s.first,s.second,out (.debt .first),out (.debt .second),out .unapplied)

example : summary (exampleFile [] 100 .absent) = .ok (100,0,0,100,0) ∧
    summary (exampleFile [11] 100 .absent) = .ok (50,50,50,50,0) ∧
    summary (exampleFile [11] 101 .absent) = .error .fractionalUnit ∧
    summary (exampleFile [11] 150 (.atPayment .first)) = .ok (100,0,0,100,50) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

example :
    let a := exampleFile [11] 101 .absent
    summary (subdivide a 2) = .ok (101,101,99,99,0) ∧
    summary (subdivide a 3) = .error .fractionalUnit ∧
    summary (subdivide (exampleFile [11] 201 .absent) 2) = .ok (200,200,0,0,2) :=
  ⟨rfl,rfl,rfl⟩

end Obligations.Audit.CalendarPaymentFamily
