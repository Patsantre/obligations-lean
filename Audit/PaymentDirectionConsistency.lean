import Audit.PaymentDischargeConsistency

namespace Obligations.Audit.PaymentDirectionConsistency
open PaymentAllocation Consistency PaymentConsistency PaymentDischargeConsistency

/-- Обстоятельства выбора очередности в момент платежа. Стороны и две
задолженности в каждой оценке фиксированы. -/
structure Facts where
  timing : PairTiming
  firstSecurity : Security
  secondSecurity : Security
  expired : Side → Bool
  direction : Direction Side

def Facts.order (f : Facts) (day : Nat) :=
  f.timing.creditOrder f.firstSecurity f.secondSecurity f.expired day f.direction

def Facts.post (f : Facts) (day : Nat) (b : Amounts) (paid : Nat) :=
  f.timing.credit f.firstSecurity f.secondSecurity f.expired day f.direction b paid

theorem feasible_of_allows {k : Order} {b : Amounts} {used : Nat} {s : Amounts}
    (allows : k.Allows b used s) : History.feasible ⟨b,used,k⟩ := by
  obtain ⟨one,two,paid,kind⟩ := allows
  have cap : used ≤ b.total := by simp only [Amounts.total] at *; omega
  refine ⟨cap,?_⟩
  cases k with
  | only side => cases side <;> simp_all [Amounts.total]
  | firstThen => trivial
  | proportional =>
    change s.first * b.second = s.second * b.first at kind
    rw [← paid]
    constructor
    · exact ⟨s.first,by simp only [Amounts.total,Nat.add_mul]; rw [← kind,Nat.mul_comm s.first b.first,Nat.mul_comm s.first b.second]⟩
    · exact ⟨s.second,by simp only [Amounts.total,Nat.add_mul]; rw [kind,Nat.mul_comm s.second b.first,Nat.mul_comm s.second b.second]⟩

theorem admissible_of_credit (a : Assessment History Unit)
    (clock : a.knownThrough.before a.cut = false) (d : Distribution a.history.balances a.history.paid)
    (run : a.history.order.credit a.history.balances a.history.paid = .ok d) :
    settlement.admissible a := by
  refine ⟨clock,?_⟩
  unfold Order.credit at run
  dsimp only at run
  generalize he : a.history.order.allocate _ _ = allocation at run
  cases allocation with
  | error e => contradiction
  | ok x => exact feasible_of_allows x.property

theorem posting_iff_witness (a : Assessment History Unit) (f : Facts)
    (clock : a.knownThrough.before a.cut = false) (s : Amounts) (out : Account → Nat) :
    (∃ d, f.post a.cut.day a.history.balances a.history.paid = .ok d ∧
      d.shares = s ∧ out (.debt .first) = a.history.balances.first - s.first ∧
      out (.debt .second) = a.history.balances.second - s.second ∧ out .unapplied = d.unapplied) ↔
    ∃ k, f.order a.cut.day = .ok k ∧ Composition.Witness combined
      {a with history := {a.history with order := k}} (s,out) := by
  unfold Facts.post PairTiming.credit
  change (∃ _, ((f.order a.cut.day).bind _ = _) ∧ _) ↔ _
  cases f.order a.cut.day with
  | error err => simp [Except.bind]
  | ok k =>
    let ak := {a with history := {a.history with order := k}}
    simp only [Except.bind,Except.ok.injEq,exists_eq_left']
    constructor
    · rintro ⟨d,run,rfl,left,right,unused⟩
      have valid := admissible_of_credit ak clock d run
      have w := posted_witness ak valid d run
      have matchOut : out = executed ak.history d := by
        apply funext
        intro c
        cases c with
        | debt side => cases side <;> first | exact left | exact right
        | unapplied => exact unused
      exact matchOut.symm ▸ w
    · intro w
      have allowed := w.1.1
      have good : settlement.admissible ak := ⟨clock,feasible_of_allows allowed⟩
      obtain ⟨d,run,_,_⟩ := credit_exists k _ _ good.2
      have wd := posted_witness ak good d run
      have same := combined_outcome_unique ak wd.1 w.1
      obtain ⟨sh,accounts⟩ := Prod.mk.inj same
      exact ⟨d,run,sh,by rw [← accounts,← sh]; rfl,by rw [← accounts,← sh]; rfl,
        by rw [← accounts]; rfl⟩

/-- В отчёте каждой версии фактов соответствует либо один полный результат,
либо причина неопределённости этой версии. -/
def report (a : Assessment History Unit) (f : Facts) :=
  (f.post a.cut.day a.history.balances a.history.paid).map
    (fun d => (d.shares,executed a.history d))

theorem report_iff_witness (a : Assessment History Unit) (f : Facts)
    (clock : a.knownThrough.before a.cut = false) (s : Amounts) (out : Account → Nat) :
    report a f = .ok (s,out) ↔ ∃ k, f.order a.cut.day = .ok k ∧
      Composition.Witness combined {a with history := {a.history with order := k}} (s,out) := by
  rw [← posting_iff_witness a f clock s out]
  unfold report
  cases f.post a.cut.day a.history.balances a.history.paid with
  | error => simp [Except.map]
  | ok d =>
    simp only [Except.map,Except.ok.injEq,Prod.mk.injEq,exists_eq_left']
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl,rfl,rfl⟩
    · rintro ⟨rfl,l,r,u⟩
      refine ⟨rfl,?_⟩
      funext c
      cases c with
      | debt side => cases side <;> first | exact l.symm | exact r.symm
      | unapplied => exact u.symm

private def totals (a : Assessment History Unit) (f : Facts) :=
  (report a f).map (fun row => (row.1,row.2 (.debt .first),row.2 (.debt .second),row.2 .unapplied))

/-- Сравнение фактических результатов, включая проверку каждой версии
на ошибку выбора очередности или расчёта. -/
def commonReport (a : Assessment History Unit) (first : Facts) (rest : List Facts) : Bool :=
  match totals a first with
  | .error _ => false
  | .ok expected => rest.all (fun f => match totals a f with
    | .error _ => false | .ok found => decide (found = expected))

theorem commonReport_iff (a : Assessment History Unit) (first : Facts) (rest : List Facts)
    (clock : a.knownThrough.before a.cut = false) :
    commonReport a first rest = true ↔
      ∃ s out, ∀ f ∈ first :: rest, ∃ k, f.order a.cut.day = .ok k ∧
        Composition.Witness combined {a with history := {a.history with order := k}} (s,out) := by
  have values (f : Facts) (s : Amounts) (out : Account → Nat) :
      totals a f = .ok (s,out (.debt .first),out (.debt .second),out .unapplied) ↔
        report a f = .ok (s,out) := by
    unfold totals
    cases report a f with
    | error => simp [Except.map]
    | ok row =>
      obtain ⟨p,q⟩ := row
      simp only [Except.map,Except.ok.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,l,r,u⟩
        refine ⟨rfl,funext (fun c => ?_)⟩
        cases c with
        | debt side => cases side <;> assumption
        | unapplied => exact u
      · rintro ⟨rfl,rfl⟩
        exact ⟨rfl,rfl,rfl,rfl⟩
  constructor
  · intro test
    unfold commonReport at test
    cases h : totals a first with
    | error => simp [h] at test
    | ok v =>
      obtain ⟨s,x,y,u⟩ := v
      let out : Account → Nat
        | .debt .first => x | .debt .second => y | .unapplied => u
      refine ⟨s,out,fun f mem => (report_iff_witness a f clock s out).mp ((values f s out).mp ?_)⟩
      rcases List.mem_cons.mp mem with rfl | tail
      · exact h
      · rw [h] at test
        have same := List.all_eq_true.mp test f tail
        cases read : totals a f with
        | error => simp [read] at same
        | ok v => simpa [read,out] using same
  · rintro ⟨s,out,all⟩
    have read (f) (mem : f ∈ first :: rest) :=
      (values f s out).mpr ((report_iff_witness a f clock s out).mpr (all f mem))
    unfold commonReport
    rw [read first (.head _)]
    exact List.all_eq_true.mpr (fun f mem => by simp [read f (.tail _ mem)])

theorem same_selection (f : Facts) (day : Nat) (side : Side) :
    ({f with direction := .promptlyAfter side} : Facts).order day =
      ({f with direction := .atPayment side} : Facts).order day ∧
    ({f with direction := .late} : Facts).order day =
      ({f with direction := .absent} : Facts).order day := by
  cases h : f.timing with
  | dated => simp [Facts.order,PairTiming.creditOrder,h]
  | withoutDeadlines x y =>
    by_cases future : day < x ∨ day < y <;> simp [Facts.order,PairTiming.creditOrder,h,future]

/-- Если назначение неизвестно полностью, три расчёта покрывают все
предусмотренные моделью сообщения должника, включая своевременное последующее
назначение, опоздавшее сообщение и отсутствие сообщения. -/
theorem unknown_direction_iff (a : Assessment History Unit) (f : Facts)
    (clock : a.knownThrough.before a.cut = false) :
    commonReport a {f with direction := .atPayment .first}
      [{f with direction := .atPayment .second},{f with direction := .absent}] = true ↔
      ∃ s out, ∀ dir : Direction Side, ∃ k, ({f with direction := dir} : Facts).order a.cut.day = .ok k ∧
        Composition.Witness combined {a with history := {a.history with order := k}} (s,out) := by
  rw [commonReport_iff _ _ _ clock]
  constructor
  · rintro ⟨s,out,all⟩
    have first := all _ (.head _)
    have second := all _ (.tail _ (.head _))
    have absent := all _ (.tail _ (.tail _ (.head _)))
    refine ⟨s,out,fun dir => ?_⟩
    cases dir with
    | absent => exact absent
    | late => rwa [(same_selection f a.cut.day .first).2]
    | atPayment side => cases side <;> assumption
    | promptlyAfter side =>
      rw [(same_selection f a.cut.day side).1]
      cases side <;> assumption
  · rintro ⟨s,out,all⟩
    refine ⟨s,out,fun facts mem => ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> apply all

private theorem designated_order (f : Facts) (day : Nat) (side : Side) (k : Order)
    (ok : ({f with direction := .atPayment side} : Facts).order day = .ok k) : k = .only side := by
  cases h : f.timing with
  | dated => simpa [Facts.order,PairTiming.creditOrder,h,eq_comm,pure,Except.pure,bind,Except.bind] using ok
  | withoutDeadlines x y =>
    by_cases future : day < x ∨ day < y
    · simp [Facts.order,PairTiming.creditOrder,h,future,bind,Except.bind,MonadExceptOf.throw] at ok
    · simpa [Facts.order,PairTiming.creditOrder,h,future,eq_comm,bind,Except.bind,pure,Except.pure] using ok

/-- При положительном платеже и хотя бы одном открытом долге полностью
неизвестное назначение исключает единую ведомость по обоим долгам. -/
theorem positive_payment_needs_direction (a : Assessment History Unit) (f : Facts)
    (clock : a.knownThrough.before a.cut = false) (paid : 0 < a.history.paid)
    (debt : 0 < a.history.balances.total) :
    commonReport a {f with direction := .atPayment .first}
      [{f with direction := .atPayment .second},{f with direction := .absent}] = false := by
  cases test : commonReport a {f with direction := .atPayment .first}
      [{f with direction := .atPayment .second},{f with direction := .absent}] with
  | false => rfl
  | true =>
    obtain ⟨s,out,all⟩ := (unknown_direction_iff a f clock).mp test
    obtain ⟨k,h,w⟩ := all (.atPayment .first)
    cases designated_order f a.cut.day .first k h
    obtain ⟨k,h,w'⟩ := all (.atPayment .second)
    cases designated_order f a.cut.day .second k h
    have left := w.1.1
    have right := w'.1.1
    change (Order.only .first).Allows a.history.balances (min a.history.paid a.history.balances.first) s at left
    change (Order.only .second).Allows a.history.balances (min a.history.paid a.history.balances.second) s at right
    simp only [Order.Allows,Amounts.total] at left right debt
    omega

/-- Общая непогашенная сумма зависит от того, сколько разрешено зачислить
при данной очередности. -/
theorem report_debt_total (a : Assessment History Unit) (f : Facts) (s : Amounts)
    (out : Account → Nat) (clock : a.knownThrough.before a.cut = false)
    (posted : report a f = .ok (s,out)) :
    ∃ k, f.order a.cut.day = .ok k ∧
      out (.debt .first) + out (.debt .second) =
        a.history.balances.total - min a.history.paid (room k a.history.balances) ∧
      out .unapplied = a.history.paid - min a.history.paid (room k a.history.balances) := by
  obtain ⟨k,selected,w⟩ := (report_iff_witness a f clock s out).mp posted
  have allocated := w.1.1.2.2.1
  change s.total = min a.history.paid (room k a.history.balances) at allocated
  obtain ⟨sides,unused⟩ := w.1.2.2
  have first := sides .first
  have second := sides .second
  change out (.debt .first) + s.first = a.history.balances.first at first
  change out (.debt .second) + s.second = a.history.balances.second at second
  change out .unapplied + s.total = a.history.paid at unused
  refine ⟨k,selected,?_,?_⟩ <;> simp only [Amounts.total] at * <;> omega

/-- Для проверенных версий определённость совокупного остатка равносильна
определённости незачисленной части, даже при разных долях каждого долга. -/
theorem same_debt_total_iff (a : Assessment History Unit) (f g : Facts)
    (s t : Amounts) (x y : Account → Nat) (clock : a.knownThrough.before a.cut = false)
    (one : report a f = .ok (s,x)) (two : report a g = .ok (t,y)) :
    (x (.debt .first) + x (.debt .second) = y (.debt .first) + y (.debt .second)) ↔
      x .unapplied = y .unapplied := by
  obtain ⟨k,_,hx,ux⟩ := report_debt_total a f s x clock one
  obtain ⟨j,_,hy,uy⟩ := report_debt_total a g t y clock two
  have cap (i : Order) : room i a.history.balances ≤ a.history.balances.total := by
    cases i with
    | only side => cases side <;> simp [room,Amounts.total] <;> omega
    | firstThen | proportional => exact Nat.le_refl _
  have ck := cap k
  have cj := cap j
  omega

/-- Если платёж помещается в каждый долг по отдельности, каждая успешная
версия даёт одинаковую сумму открытых долгов. -/
theorem small_payment_total (a : Assessment History Unit) (f : Facts) (s : Amounts)
    (out : Account → Nat) (clock : a.knownThrough.before a.cut = false)
    (one : a.history.paid ≤ a.history.balances.first) (two : a.history.paid ≤ a.history.balances.second)
    (posted : report a f = .ok (s,out)) :
    out (.debt .first) + out (.debt .second) = a.history.balances.total - a.history.paid ∧
      out .unapplied = 0 := by
  obtain ⟨k,_,total,unused⟩ := report_debt_total a f s out clock posted
  have enough : a.history.paid ≤ room k a.history.balances := by
    cases k with
    | only side => cases side <;> assumption
    | firstThen | proportional => simp [room,Amounts.total]; omega
  rw [Nat.min_eq_left enough] at total unused
  exact ⟨total,by omega⟩

/-- Остатки выбранного долга во всех версиях, совместимых с известной общей
суммой. Ошибка проводки сохраняется, пустой ответ означает отсутствие версии. -/
def balancesAtTotal (a : Assessment History Unit) (side : Side) (total : Nat) :
    List Facts → Except Unresolved (List Nat)
  | [] => .ok []
  | f :: fs => do
    let (_,out) ← report a f
    let rest ← balancesAtTotal a side total fs
    if out (.debt .first) + out (.debt .second) = total then
      return out (.debt side) :: rest
    return rest

theorem balancesAtTotal_exact (a : Assessment History Unit) (side : Side) (total : Nat)
    (clock : a.knownThrough.before a.cut = false) (fs : List Facts) (xs : List Nat)
    (run : balancesAtTotal a side total fs = .ok xs) (n : Nat) :
    n ∈ xs ↔ ∃ f ∈ fs, ∃ k s out, f.order a.cut.day = .ok k ∧
      Composition.Witness combined {a with history := {a.history with order := k}} (s,out) ∧
      out (.debt .first) + out (.debt .second) = total ∧ out (.debt side) = n := by
  let fits (f : Facts) := ∃ k s out, f.order a.cut.day = .ok k ∧
      Composition.Witness combined {a with history := {a.history with order := k}} (s,out) ∧
      out (.debt .first) + out (.debt .second) = total ∧ out (.debt side) = n
  change _ ↔ ∃ f ∈ fs, fits f
  induction fs generalizing xs with
  | nil => cases run; simp
  | cons f fs ih =>
    cases h : report a f with
    | error err => simp [balancesAtTotal,h,bind,Except.bind] at run
    | ok row =>
      obtain ⟨s,out⟩ := row
      have head : fits f ↔ out (.debt .first) + out (.debt .second) = total ∧ out (.debt side) = n := by
        constructor
        · rintro ⟨k,s',out',sel,w,sum,val⟩
          cases Except.ok.inj (h.symm.trans ((report_iff_witness a f clock s' out').mpr ⟨k,sel,w⟩))
          exact ⟨sum,val⟩
        · rintro ⟨sum,val⟩
          obtain ⟨k,sel,w⟩ := (report_iff_witness a f clock s out).mp h
          exact ⟨k,s,out,sel,w,sum,val⟩
      cases tail : balancesAtTotal a side total fs with
      | error err => simp [balancesAtTotal,h,tail,bind,Except.bind] at run
      | ok rest =>
        have split : (∃ g ∈ f :: fs, fits g) ↔ fits f ∨ ∃ g ∈ fs, fits g := by
          constructor
          · rintro ⟨g,hg,ok⟩
            rcases List.mem_cons.mp hg with rfl | mem
            · exact Or.inl ok
            · exact Or.inr ⟨g,mem,ok⟩
          · rintro (ok | ⟨g,mem,ok⟩)
            · exact ⟨f,.head _,ok⟩
            · exact ⟨g,.tail _ mem,ok⟩
        rw [split,head,← ih rest tail]
        by_cases hit : out (.debt .first) + out (.debt .second) = total <;>
          simp [balancesAtTotal,h,tail,hit,bind,Except.bind,pure,Except.pure] at run <;>
          subst xs <;> simp [hit,List.mem_cons,eq_comm]

/-- Непустой список, состоящий из нулей, подтверждает прекращение требования
для каждой версии, объясняющей наблюдаемую сумму. -/
def confirmsDischarge (xs : List Nat) : Bool := !xs.isEmpty && xs.all (· == 0)

theorem confirmsDischarge_iff (xs : List Nat) (debtor creditor : P) (pay : Nat → A) :
    confirmsDischarge xs = true ↔ (∃ n ∈ xs, True) ∧
      ∀ n ∈ xs, Money.paymentDuty debtor creditor pay n = none := by
  have closed (n : Nat) : Money.paymentDuty debtor creditor pay n = none ↔ n = 0 := by
    by_cases h : n = 0 <;> simp [Money.paymentDuty,h]
  cases xs with
  | nil => simp [confirmsDischarge,List.isEmpty]
  | cons h t =>
    simp [confirmsDischarge,List.isEmpty,List.all_eq_true,closed]
    exact fun _ _ => ⟨h,Or.inl rfl⟩

/-- Критерий прекращения по наблюдаемой сумме требует хотя бы одного
объясняющего её исхода. В каждом таком исходе остаточное требование исчезает. -/
theorem observed_discharge_iff (a : Assessment History Unit) (side : Side) (total : Nat)
    (clock : a.knownThrough.before a.cut = false) (fs : List Facts) (xs : List Nat)
    (run : balancesAtTotal a side total fs = .ok xs) (debtor creditor : P) (pay : Nat → A) :
    let explains := fun (n : Nat) => ∃ f ∈ fs, ∃ k s out, f.order a.cut.day = .ok k ∧
      Composition.Witness combined {a with history := {a.history with order := k}} (s,out) ∧
      out (.debt .first) + out (.debt .second) = total ∧ out (.debt side) = n
    confirmsDischarge xs = true ↔ (∃ n, explains n) ∧
      ∀ n, explains n → Money.paymentDuty debtor creditor pay n = none := by
  dsimp only
  rw [confirmsDischarge_iff xs debtor creditor pay]
  simp only [balancesAtTotal_exact a side total clock fs xs run,and_true]

private def file : Assessment History Unit := ⟨⟨⟨100,90⟩,150,.only .first⟩,⟨6,0⟩,⟨6,0⟩,()⟩
private def timely : Facts := ⟨.dated 4 8,.unsecured,.unsecured,fun _ => false,.atPayment .first⟩

/-- В двух версиях одного платежа расходятся оба индивидуальных остатка,
хотя общий остаток определён. Повторный расчёт показывает границу этого вывода
при большей сумме платежа. -/
theorem debt_total_examples :
    let read := fun (a : Assessment History Unit) (f : Facts) =>
      (report a f).map (fun row =>
        let x := row.2 (.debt .first)
        let y := row.2 (.debt .second)
        (x,y,x+y,row.2 .unapplied))
    let small := {file with history := {file.history with paid := 60}}
    let second := {timely with direction := .atPayment .second}
    read small timely = .ok (40,90,130,0) ∧ read small second = .ok (100,30,130,0) ∧
      read file timely = .ok (0,90,90,50) ∧ read file second = .ok (100,0,100,60) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- В реконструкции три возможных назначения: на первый договор, на второй
и отсутствие сообщения. Проверяем, какой долг закрыт при данном общем остатке. -/
theorem observed_total_examples :
    let fs := [timely,{timely with direction := .atPayment .second},{timely with direction := .absent}]
    let read := fun total side => (balancesAtTotal file side total fs).map confirmsDischarge
    read 90 .first = .ok true ∧ read 90 .second = .ok false ∧
      read 100 .first = .ok false ∧ read 100 .second = .ok true ∧
      balancesAtTotal file .first 91 fs = .ok [] ∧
      balancesAtTotal file .first 90 (fs ++ [{timely with timing := .withoutDeadlines 4 8}]) =
        .error .claimNotYetArisen := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem direction_and_gaps :
    let read := fun f => (report file f).map (fun (v : Amounts × (Account → Nat)) => (v.2 (.debt .second),v.2 .unapplied))
    read timely = .ok (90,50) ∧ read {timely with direction := .late} = .ok (40,0) ∧
    read {timely with expired := fun _ => true,direction := .late} = .error .bothTimeBarredWithoutDesignation ∧
    read {timely with expired := fun _ => true} = .ok (90,50) ∧
    read {timely with timing := .withoutDeadlines 4 8} = .error .claimNotYetArisen ∧
    read {timely with timing := .dated 4 4,direction := .absent} = .error .fractionalUnit := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example : commonReport file timely [{timely with direction := .promptlyAfter .first}] = true ∧
    commonReport file timely [{timely with direction := .late}] = false ∧
    commonReport file timely [{timely with timing := .withoutDeadlines 4 8}] = false := by
  exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.PaymentDirectionConsistency
