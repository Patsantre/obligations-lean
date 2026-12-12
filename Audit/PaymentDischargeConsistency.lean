import Audit.PaymentConsistency
import Audit.FiniteOutcomes

namespace Obligations.Audit.PaymentDischargeConsistency
open PaymentAllocation PaymentConsistency

def room (order : Order) (b : Amounts) : Nat :=
  match order with
  | .only .first => b.first
  | .only .second => b.second
  | _ => b.total

/-- Допустимость задаётся для фактически распределяемой суммы. Избыток
разрешён, в том числе когда платёж назначен только на один из долгов. -/
theorem credit_exists (order : Order) (b : Amounts) (paid : Nat)
    (fits : History.feasible ⟨b, min paid (room order b), order⟩) :
    ∃ d, order.credit b paid = .ok d ∧ d.unapplied = paid - min paid (room order b) ∧
      order.Allows b (min paid (room order b)) d.shares := by
  obtain ⟨part,h⟩ := allocate_exists _ fits
  change order.allocate b (min paid (room order b)) = .ok part at h
  cases order with
  | only side => cases side <;> simp only [room] at h ⊢ <;>
      simp only [Order.credit, h, Bind.bind, Except.bind, pure, Except.pure] <;> exact ⟨_,rfl,rfl,part.property⟩
  | firstThen side => simp only [room] at h ⊢
                      simp only [Order.credit, h, Bind.bind, Except.bind, pure, Except.pure]
                      exact ⟨_,rfl,rfl,part.property⟩
  | proportional => simp only [room] at h ⊢
                    simp only [Order.credit, h, Bind.bind, Except.bind, pure, Except.pure]
                    exact ⟨_,rfl,rfl,part.property⟩

private def balance (b : Amounts) : Side → Nat
  | .first => b.first
  | .second => b.second

/-- Проверка остаточного требования по каждой стороне через обычный расчёт
исполнения денежной обязанности. -/
theorem remainingClaim_after_credit (debtor creditor : Party) (pay : Nat → Act)
    (b : Amounts) (paid : Nat) (d : Distribution b paid) (side : Side) :
    let due := balance b side
    let received := balance d.shares side
    let original : Obligation Party Act := ⟨debtor, creditor, .perform (pay due)⟩
    let within : received ≤ due := by cases side <;> first | exact d.withinFirst | exact d.withinSecond
    Money.remainingClaim original pay ⟨due, received⟩ rfl (.credited within) = none ↔ received = due := by
  dsimp only
  have cap : balance d.shares side ≤ balance b side := by
    cases side <;> first | exact d.withinFirst | exact d.withinSecond
  simp only [Money.remainingClaim, Money.PaymentEvent.balance, Money.paymentDuty]
  split <;> simp_all <;> omega

theorem credit_conserves (b : Amounts) (paid : Nat) (d : Distribution b paid) :
    (b.first - d.shares.first) + (b.second - d.shares.second) + paid = b.total + d.unapplied := by
  have used := d.accountedFor
  have a := d.withinFirst
  have c := d.withinSecond
  simp only [Amounts.total] at *
  omega

open Consistency

inductive Account where | debt (side : Side) | unapplied
inductive Rule where | allocation | execution

private def usable (h : History) := min h.paid (room h.order h.balances)

private def ledger (h : History) (shares : Amounts) : Account → Nat
  | .debt side => balance h.balances side - balance shares side
  | .unapplied => h.paid - shares.total

def executed (h : History) (d : Distribution h.balances h.paid) : Account → Nat
  | .unapplied => d.unapplied
  | .debt side =>
    let offer : PartialPerformance.Offer := ⟨balance h.balances side, balance d.shares side⟩
    let within : offer.offered ≤ offer.due := by
      cases side <;> first | exact d.withinFirst | exact d.withinSecond
    (Money.PaymentEvent.credited within).balance

/-- Один остаток по каждому долгу и одна незачисленная сумма. Условия
входа относятся к наибольшей сумме, которую можно назначить на эти долги. -/
def settlement : Model History Unit Rule Account Nat (Account → Nat) where
  admissible a := a.knownThrough.before a.cut = false ∧
    History.feasible {a.history with paid := usable a.history}
  possible a out := ∃ shares, a.history.order.Allows a.history.balances (usable a.history) shares ∧
    out = ledger a.history shares
  derives a rule key n := match rule with
    | .allocation => ∃ shares, a.history.order.Allows a.history.balances (usable a.history) shares ∧
        ledger a.history shares key = n
    | .execution => ∃ d, a.history.order.credit a.history.balances a.history.paid = .ok d ∧
        executed a.history d key = n
  satisfies out key n := out key = n
  gap _ _ := False

theorem settlement_realizable : JointlyRealizable settlement := by
  intro a valid
  let h := a.history
  obtain ⟨d, post, unused, allowed⟩ := credit_exists h.order h.balances h.paid valid.2
  refine ⟨ledger h d.shares, ⟨_, allowed, rfl⟩, ?_⟩
  intro rule key n claim
  cases rule with
  | allocation =>
    obtain ⟨shares, asRule, val⟩ := claim
    have same := h.order.shares_unique _ _ _ _ allowed asRule
    cases same
    exact val
  | execution =>
    obtain ⟨other, computed, val⟩ := claim
    have same := Except.ok.inj (post.symm.trans computed)
    subst other
    change ledger h d.shares key = n
    rw [← val]
    cases key with
    | debt => rfl
    | unapplied =>
      change h.paid - d.shares.total = d.unapplied
      rw [allowed.2.2.1, unused]

theorem settlement_compatible : Compatible settlement :=
  joint_implies_compatible _ settlement_realizable

/-- Распределение получает ту часть платежа, которую можно назначить на долги.
Расчёт исполнения получает весь фактически поступивший платёж. -/
def forDistribution : Projection History Unit History Unit :=
  ⟨fun h => {h with paid := usable h},id⟩

def reconciled (a : Assessment History Unit) (shares : Amounts) (out : Account → Nat) : Prop :=
  (∀ side, out (.debt side) + balance shares side = balance a.history.balances side) ∧
  out .unapplied + shares.total = a.history.paid

def combined := Composition.model distribution settlement forDistribution Projection.identity reconciled

theorem combined_admissible (a : Assessment History Unit) :
    combined.admissible a ↔ settlement.admissible a := by
  constructor
  · exact And.right
  · intro h
    exact ⟨h,h⟩

theorem combined_outcome_unique (a : Assessment History Unit) {x y}
    (px : combined.possible a x) (py : combined.possible a y) : x = y := by
  obtain ⟨sx,ox⟩ := x
  obtain ⟨sy,oy⟩ := y
  obtain ⟨leftX,⟨usedX,hx,rfl⟩,_⟩ := px
  obtain ⟨leftY,⟨usedY,hy,rfl⟩,_⟩ := py
  cases a.history.order.shares_unique _ _ _ _ leftX leftY
  cases a.history.order.shares_unique _ _ _ _ hx hy
  rfl

theorem allocation_and_settlement_joint : JointlyRealizable combined := by
  apply Composition.joint_of_agreement _ _ _ _ _ distribution_realizable settlement_realizable
  intro a shares out _ _ allocated settled
  obtain ⟨other,allowed,rfl⟩ := settled
  change a.history.order.Allows a.history.balances (usable a.history) shares at allocated
  cases a.history.order.shares_unique _ _ _ _ allocated allowed
  constructor
  · intro side
    change balance a.history.balances side - balance shares side + balance shares side = _
    cases side
    · exact Nat.sub_add_cancel allocated.1
    · exact Nat.sub_add_cancel allocated.2.1
  · change a.history.paid - shares.total + shares.total = _
    apply Nat.sub_add_cancel
    rw [allocated.2.2.1]
    exact Nat.min_le_left _ _

theorem combined_covers_payment (a : Assessment History Unit) (valid : settlement.admissible a) :
    ∃ o, Composition.Witness combined a o ∧ reconciled a o.1 o.2 := by
  obtain ⟨o,h,all⟩ := allocation_and_settlement_joint a ((combined_admissible a).mpr valid)
  exact ⟨o,⟨h,all⟩,h.2.2⟩

example :
    ((Order.only .first).credit ⟨100,90⟩ 150).map (fun d => (d.shares,d.unapplied)) = .ok (⟨100,0⟩,50) ∧
    ((Order.firstThen .first).credit ⟨100,90⟩ 150).map (fun d => (d.shares,d.unapplied)) = .ok (⟨100,50⟩,0) ∧
    (Order.proportional.credit ⟨100,90⟩ 200).map (fun d => (d.shares,d.unapplied)) = .ok (⟨100,90⟩,10) := by
  exact ⟨rfl,rfl,rfl⟩
/-- Сверка обеих цен и неизрасходованной суммы одной квитанции. -/
private def balancesMatch (h : History) (shares : Amounts) (out : Account → Nat) : Bool :=
  decide (out (.debt .first) + shares.first = h.balances.first ∧
    out (.debt .second) + shares.second = h.balances.second ∧
    out .unapplied + shares.total = h.paid)

private theorem match_distribution (h : History) (d : Distribution h.balances h.paid)
    (out : Account → Nat) : balancesMatch h d.shares out = true ↔ out = executed h d := by
  have one := d.withinFirst
  have two := d.withinSecond
  have used := d.accountedFor
  simp only [balancesMatch,decide_eq_true_eq]
  constructor
  · rintro ⟨first,second,rest⟩
    funext k
    cases k with
    | unapplied => change out .unapplied = d.unapplied; omega
    | debt side =>
      cases side <;> change _ = _ - _ <;> dsimp only [balance] at * <;> omega
  · rintro rfl
    exact ⟨Nat.sub_add_cancel one,Nat.sub_add_cancel two,Nat.add_comm .. |>.trans used⟩

/-- Две ведомости получены из возможных распределений одной квитанции.
После сверки каждая пара в точности воспроизводит одну из исходных проводок. -/
theorem payment_join_exact (h : History) (posts : List (Distribution h.balances h.paid))
    (shares : Amounts) (out : Account → Nat) :
    (shares,out) ∈ Composition.joinOutcomes (posts.map Distribution.shares) (posts.map (executed h))
      (balancesMatch h) ↔ ∃ d ∈ posts, shares = d.shares ∧ out = executed h d := by
  rw [Composition.mem_joinOutcomes]
  constructor
  · rintro ⟨mem,_,ok⟩
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
    exact ⟨d,hd,rfl,(match_distribution h d out).mp ok⟩
  · rintro ⟨d,hd,rfl,rfl⟩
    exact ⟨List.mem_map.mpr ⟨d,hd,rfl⟩,List.mem_map.mpr ⟨d,hd,rfl⟩,
      (match_distribution h d _).mpr rfl⟩

/-- При фиксированной очередности успешная проводка даёт совместный
свидетель распределения платежа и прекращения требований. -/
theorem posted_witness (a : Assessment History Unit) (valid : settlement.admissible a)
    (d : Distribution a.history.balances a.history.paid)
    (run : a.history.order.credit a.history.balances a.history.paid = .ok d) :
    Composition.Witness combined a (d.shares,executed a.history d) := by
  obtain ⟨p,hp,_,allowed⟩ := credit_exists _ _ _ valid.2
  cases Except.ok.inj (hp.symm.trans run)
  obtain ⟨⟨shares,out⟩,w⟩ := allocation_and_settlement_joint a ((combined_admissible a).mpr valid)
  have eq := a.history.order.shares_unique _ _ _ _ w.1.1 allowed
  change shares = d.shares at eq
  subst shares
  have matched : balancesMatch a.history d.shares out = true := by
    obtain ⟨sides,unused⟩ := w.1.2.2
    exact decide_eq_true ⟨sides .first,sides .second,unused⟩
  cases (match_distribution _ _ _).mp matched
  exact w

/-- На фиксированных датах список проводок покрывает все рассматриваемые
очередности. Сверка ведомостей точно восстанавливает объединение свидетелей
по этим трактовкам; в каждой паре используется одна очередность. -/
theorem joined_books_iff_witness (a : Assessment History Unit) (orders : List Order)
    (posts : List (Distribution a.history.balances a.history.paid))
    (valid : ∀ k ∈ orders, settlement.admissible {a with history := {a.history with order := k}})
    (posted : ∀ d, d ∈ posts ↔ ∃ k ∈ orders, k.credit a.history.balances a.history.paid = .ok d)
    (shares : Amounts) (out : Account → Nat) :
    (shares,out) ∈ Composition.joinOutcomes (posts.map Distribution.shares)
      (posts.map (executed a.history)) (balancesMatch a.history) ↔
      ∃ k ∈ orders, Composition.Witness combined
        {a with history := {a.history with order := k}} (shares,out) := by
  rw [payment_join_exact]
  constructor
  · rintro ⟨d,hd,rfl,rfl⟩
    obtain ⟨k,hk,run⟩ := (posted d).mp hd
    exact ⟨k,hk,posted_witness _ (valid k hk) d run⟩
  · rintro ⟨k,hk,w⟩
    let atOrder := {a with history := {a.history with order := k}}
    have good := valid k hk
    obtain ⟨d,run,_,_⟩ := credit_exists k a.history.balances a.history.paid good.2
    have same := combined_outcome_unique atOrder w.1 (posted_witness atOrder good d run).1
    exact ⟨d,(posted d).mpr ⟨k,hk,run⟩,congrArg Prod.fst same,congrArg Prod.snd same⟩

/-- Расчёт всех предложенных очередностей сохраняет ошибку при невозможной
проводке, в том числе при непредставимых пропорциональных долях. -/
def creditOrders (b : Amounts) (paid : Nat) (orders : List Order) :=
  orders.mapM (fun k => k.credit b paid)

theorem joined_books_from_orders (a : Assessment History Unit) (orders : List Order)
    (valid : ∀ k ∈ orders, settlement.admissible {a with history := {a.history with order := k}}) :
    ∃ posts, creditOrders a.history.balances a.history.paid orders = .ok posts ∧
      ∀ shares out, (shares,out) ∈ Composition.joinOutcomes (posts.map Distribution.shares)
        (posts.map (executed a.history)) (balancesMatch a.history) ↔
        ∃ k ∈ orders, Composition.Witness combined
          {a with history := {a.history with order := k}} (shares,out) := by
  suffices build : ∃ posts, creditOrders a.history.balances a.history.paid orders = .ok posts ∧
      ∀ d, d ∈ posts ↔ ∃ k ∈ orders, k.credit a.history.balances a.history.paid = .ok d by
    obtain ⟨posts,run,complete⟩ := build
    exact ⟨posts,run,joined_books_iff_witness a orders posts valid complete⟩
  induction orders with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons k ks ih =>
    obtain ⟨d,hd,_,_⟩ := credit_exists k a.history.balances a.history.paid (valid k (.head _)).2
    obtain ⟨posts,run,complete⟩ := ih (fun o ho => valid o (.tail _ ho))
    refine ⟨d :: posts,?_,?_⟩
    · change List.mapM _ (k :: ks) = _
      rw [List.mapM_cons,hd]
      change (creditOrders a.history.balances a.history.paid ks).bind _ = _
      rw [run]
      rfl
    · intro v
      rw [List.mem_cons,complete]
      constructor
      · rintro (rfl | ⟨other,mem,h⟩)
        · exact ⟨k,.head _,hd⟩
        · exact ⟨other,.tail _ mem,h⟩
      · rintro ⟨other,mem,h⟩
        rcases List.mem_cons.mp mem with rfl | tail
        · exact Or.inl (Except.ok.inj (h.symm.trans hd))
        · exact Or.inr ⟨other,tail,h⟩

/-- Два варианта назначения одной суммы. Возможны только две согласованные
пары, хотя до сверки из двух ведомостей можно составить четыре. -/
theorem disputed_direction_books :
    let h : History := ⟨⟨100,90⟩,150,.only .first⟩
    (do
      let posts ← creditOrders h.balances h.paid [.only .first,.firstThen .first]
      let joined := Composition.joinOutcomes (posts.map Distribution.shares)
        (posts.map (executed h)) (balancesMatch h)
      return joined.map (fun (row : Amounts × (Account → Nat)) =>
        (row.1.first,row.1.second,row.2 (.debt .first),row.2 (.debt .second),row.2 .unapplied))) =
        .ok [(100,0,0,90,50),(100,50,0,40,0)] := by rfl

/-- Восстановление очередности по наблюдаемой части проводки. Предикат
может проверять любое сочетание зачисленных сумм и остатков. -/
def supportedOrders (h : History) (orders : List Order)
    (matchesBook : Amounts → (Account → Nat) → Bool) : List Order :=
  orders.filter fun k =>
    match k.credit h.balances h.paid with
    | .error _ => false
    | .ok d => matchesBook d.shares (executed h d)

theorem supportedOrders_exact (a : Assessment History Unit) (orders : List Order)
    (matchesBook : Amounts → (Account → Nat) → Bool)
    (valid : ∀ k ∈ orders, settlement.admissible {a with history := {a.history with order := k}})
    (k : Order) :
    k ∈ supportedOrders a.history orders matchesBook ↔ k ∈ orders ∧
      ∃ shares out, Composition.Witness combined
        {a with history := {a.history with order := k}} (shares,out) ∧ matchesBook shares out = true := by
  simp only [supportedOrders,List.mem_filter]
  apply and_congr_right
  intro hk
  let atOrder := {a with history := {a.history with order := k}}
  obtain ⟨d,hd,_,_⟩ := credit_exists k _ _ (valid k hk).2
  rw [hd]
  have w := posted_witness atOrder (valid k hk) d hd
  constructor
  · intro test
    exact ⟨_,_,w,test⟩
  · rintro ⟨shares,out,other,test⟩
    have same := combined_outcome_unique atOrder other.1 w.1
    cases same
    exact test

/-- Остаток второго долга различает очередности при платеже 150.
При платеже 80 обе дают одну и ту же проводку. -/
theorem recover_direction_examples :
    let orders : List Order := [.only .first,.firstThen .first]
    supportedOrders ⟨⟨100,90⟩,150,.only .first⟩ orders
      (fun _ out => out (.debt .second) == 40) = [.firstThen .first] ∧
    supportedOrders ⟨⟨100,90⟩,80,.only .first⟩ orders
      (fun s out => s.first == 80 && out (.debt .second) == 90) = orders ∧
    supportedOrders ⟨⟨100,90⟩,150,.only .first⟩ orders
      (fun s out => s.second == 0 && out (.debt .second) == 40) = [] := by
  exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.PaymentDischargeConsistency
