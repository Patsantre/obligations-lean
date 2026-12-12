import Obligations.Money

/-! Сарбаш, гл. 2, § 14, с. 80–82. Один денежный долг, причитающиеся суммы
уже установлены. Рассматривается общий гражданско-правовой режим.
Все денежные величины в одном расчёте выражаются в одинаковых единицах. -/

namespace Obligations.PaymentComponents

inductive OrdinaryPart where
  | costs
  | useInterest
  | principal
  deriving DecidableEq

/-- Предполагается, что применимое соглашение об очередности действительно.
Оно может переставить три составляющие ст. 319. Проценты по ст. 395 имеют
собственную очередь после них. Сарбаш помещает санкции в последнюю очередь
(гл. 2 § 14, с. 82). Для процентов по ст. 395 та же очередность отдельно
указана в п. 37 постановления Пленума ВС РФ № 54. -/
structure Priority where
  first : OrdinaryPart
  second : OrdinaryPart
  third : OrdinaryPart
  different : first ≠ second ∧ second ≠ third ∧ first ≠ third
  deriving DecidableEq

def statutory : Priority := ⟨.costs, .useInterest, .principal, by decide⟩

structure Debt where
  costs : Nat
  useInterest : Nat
  principal : Nat
  delayInterest : Nat
  deriving DecidableEq

def Debt.total (d : Debt) := d.costs + d.useInterest + d.principal + d.delayInterest

def Debt.amount (d : Debt) : OrdinaryPart → Nat
  | .costs => d.costs
  | .useInterest => d.useInterest
  | .principal => d.principal

def Debt.setAmount (d : Debt) (part : OrdinaryPart) (amount : Nat) : Debt :=
  match part with
  | .costs => { d with costs := amount }
  | .useInterest => { d with useInterest := amount }
  | .principal => { d with principal := amount }

structure Settlement where
  remaining : Debt
  unapplied : Nat
  deriving DecidableEq

/-- В текущую очередь зачисляется меньшая из двух сумм. Обе разности
натуральные: если платёж исчерпан, на следующую очередь переходит ноль. -/
def Settlement.payPart (s : Settlement) (part : OrdinaryPart) : Settlement :=
  let due := s.remaining.amount part
  ⟨s.remaining.setAmount part (due - s.unapplied), s.unapplied - due⟩

def Debt.settle (d : Debt) (paid : Nat) (order : Priority := statutory) : Settlement :=
  let start : Settlement := ⟨d, paid⟩
  let ordinary := ((start.payPart order.first).payPart order.second).payPart order.third
  ⟨{ ordinary.remaining with delayInterest := d.delayInterest - ordinary.unapplied },
    ordinary.unapplied - d.delayInterest⟩

private theorem stepConserves (s : Settlement) (part : OrdinaryPart) :
    (s.payPart part).remaining.total + s.unapplied =
      s.remaining.total + (s.payPart part).unapplied := by
  cases part <;> simp only [Settlement.payPart, Debt.amount, Debt.setAmount, Debt.total] <;> omega

/-- Уменьшение всей задолженности равно фактически зачисленной части платежа. -/
theorem settlementConserves (d : Debt) (paid : Nat) (order : Priority) :
    (d.settle paid order).remaining.total + paid = d.total + (d.settle paid order).unapplied := by
  let start : Settlement := ⟨d, paid⟩
  let a := start.payPart order.first
  let b := a.payPart order.second
  let c := b.payPart order.third
  have ha := stepConserves start order.first
  have hb := stepConserves a order.second
  have hc := stepConserves b order.third
  change a.remaining.total + paid = d.total + a.unapplied at ha
  change b.remaining.total + a.unapplied = a.remaining.total + b.unapplied at hb
  change c.remaining.total + b.unapplied = b.remaining.total + c.unapplied at hc
  have unaffected (s : Settlement) (part : OrdinaryPart) :
      (s.payPart part).remaining.delayInterest = s.remaining.delayInterest := by cases part <;> rfl
  have same : c.remaining.delayInterest = d.delayInterest :=
    (unaffected b order.third).trans ((unaffected a order.second).trans (unaffected start order.first))
  change c.remaining.costs + c.remaining.useInterest + c.remaining.principal +
    (d.delayInterest - c.unapplied) + paid = d.total + (c.unapplied - d.delayInterest)
  simp only [Debt.total] at hc hb ha ⊢
  omega

/-- При любой допустимой перестановке трёх обычных частей до процентов
за просрочку доходит лишь сумма сверх всех трёх. Избыток над всем долгом
отражается отдельно и может быть урегулирован по другому основанию. -/
theorem lastInLine (d : Debt) (paid : Nat) (order : Priority) :
    (d.settle paid order).remaining.delayInterest =
      d.delayInterest - (paid - (d.costs + d.useInterest + d.principal)) ∧
    (d.settle paid order).unapplied = paid - d.total := by
  obtain ⟨first, second, third, different⟩ := order
  obtain ⟨h12, h23, h13⟩ := different
  cases first <;> cases second <;> cases third <;> try contradiction
  all_goals simp [Debt.settle, Settlement.payPart, Debt.amount, Debt.setAmount, Debt.total,
      Nat.sub_sub, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem remainingPrincipalBound (d : Debt) (paid : Nat) (order : Priority) :
    (d.settle paid order).remaining.principal ≤ d.principal := by
  have step (s : Settlement) (part : OrdinaryPart) :
      (s.payPart part).remaining.principal ≤ s.remaining.principal := by
    cases part <;> simp [Settlement.payPart, Debt.amount, Debt.setAmount, Nat.sub_le]
  exact Nat.le_trans (step _ order.third) (Nat.le_trans (step _ order.second) (step _ order.first))

/-- В законной очереди основная сумма начинает уменьшаться, когда платёж
превышает сумму издержек и процентов за пользование. -/
theorem statutoryPrincipal (d : Debt) (paid : Nat) :
    (d.settle paid).remaining.principal =
      d.principal - (paid - (d.costs + d.useInterest)) := by
  simp [Debt.settle, statutory, Settlement.payPart, Debt.setAmount, Debt.amount, Nat.sub_sub]

/-- Казус автора, единица — тысяча рублей. Из присуждённого миллиона уплачено
600. После зачисления остаётся требование кредитора к заёмщику на 400. -/
example :
    let judgment : Debt := ⟨200, 300, 500, 0⟩
    let result := judgment.settle 600
    result = ⟨⟨0, 0, 400, 0⟩, 0⟩ ∧
    Money.paymentDuty "заёмщик" "кредитор" id result.remaining.principal =
      some ⟨"заёмщик", "кредитор", .perform 400⟩ :=
  ⟨rfl, rfl⟩

end Obligations.PaymentComponents
