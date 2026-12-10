import Obligations.Money

/-! Сарбаш, гл. 2, § 2, с. 38–42. Два кредитора имеют денежные требования
к одному должнику. Должник не участвовал в соглашении об очередности. Он
надлежаще заплатил младшему кредитору по собственному долгу перед ним.
По соглашению кредиторов часть этого платежа причитается старшему.
Рассматриваем один такой платёж без процентов, новых долгов и иных платежей. -/

namespace Obligations.Intercreditor
open Money

structure Claims where
  senior : Nat
  junior : Nat

def Claims.total (c : Claims) := c.senior + c.junior

/-- Сколько должник фактически уплатил младшему в погашение его требования. -/
structure Receipt (before : Claims) where
  paid : Nat
  withinClaim : paid ≤ before.junior

structure Position where
  claims : Claims
  stillToForward : Nat
  covered : stillToForward ≤ claims.senior

variable {before : Claims}

/-- share вычислена юристом по соглашению. Младший уже получил весь paid,
но ещё ничего не перечислил старшему. -/
def Receipt.allocate (r : Receipt before) (share : Nat) (_withinReceipt : share ≤ r.paid)
    (withinSenior : share ≤ before.senior) : Position where
  claims := ⟨before.senior, before.junior - r.paid⟩
  stillToForward := share
  covered := withinSenior

/-- Младший действительно передал amount старшему. Часть требования старшего
в этом размере переходит к младшему. -/
def Position.forward (p : Position) (amount : Nat) (_withinShare : amount ≤ p.stillToForward) :
    Position where
  claims := ⟨p.claims.senior - amount, p.claims.junior + amount⟩
  stillToForward := p.stillToForward - amount
  covered := Nat.sub_le_sub_right p.covered amount

theorem receiptReducesTotalOnce (r : Receipt before) (share : Nat)
    (hr : share ≤ r.paid) (hs : share ≤ before.senior) :
    (r.allocate share hr hs).claims.total + r.paid = before.total := by
  have cap := r.withinClaim
  simp only [Receipt.allocate, Claims.total]
  omega

/-- До перечисления между кредиторами условия распределения не меняют
остатки требований к должнику после его надлежащего платежа. -/
theorem allocationDoesNotMoveClaims (r : Receipt before) (x y : Nat)
    (xr : x ≤ r.paid) (xs : x ≤ before.senior) (yr : y ≤ r.paid) (ys : y ≤ before.senior) :
    (r.allocate x xr xs).claims = (r.allocate y yr ys).claims := rfl

theorem forwardingPreservesTotal (p : Position) (amount : Nat) (h : amount ≤ p.stillToForward) :
    (p.forward amount h).claims.total = p.claims.total := by
  have cap := p.covered
  simp only [Position.forward, Claims.total]
  omega

/-- Если младший перечисляет в два приёма, итоговые требования и остаток
к перечислению те же, что при однократной передаче той же суммы. -/
theorem twoTransfersEqualOne (p : Position) (x y : Nat) (h : x + y ≤ p.stillToForward) :
    (p.forward x (by omega)).forward y (by simp only [Position.forward]; omega) =
      p.forward (x + y) h := by
  simp [Position.forward, Nat.sub_sub, Nat.add_assoc]

theorem cannotForwardTwiceInFull (p : Position) (more : Nat) (positive : 0 < more) :
    ¬ more ≤ (p.forward p.stillToForward (Nat.le_refl _)).stillToForward := by
  simp only [Position.forward, Nat.sub_self]
  omega

/-- После передачи положительной суммы младшему принадлежит требование к тому
же должнику в размере собственного остатка плюс перешедшая часть требования. -/
theorem juniorClaimAfterForward {Party Act : Type} (borrower junior : Party) (pay : Nat → Act)
    (p : Position) (amount : Nat) (withinShare : amount ≤ p.stillToForward) (positive : 0 < amount) :
    ∃ duty, paymentDuty borrower junior pay (p.forward amount withinShare).claims.junior = some duty ∧
      duty.MatchesClaim junior borrower (.perform (pay (p.claims.junior + amount))) := by
  have nonzero : p.claims.junior + amount ≠ 0 := by omega
  refine ⟨⟨borrower, junior, .perform (pay (p.claims.junior + amount))⟩, ?_, rfl, rfl, rfl⟩
  simp [paymentDuty, Position.forward, nonzero]

/-- Казус из таблицы в README, суммы в тыс. рублей. -/
example :
    let r : Receipt ⟨80, 50⟩ := ⟨30, by decide⟩
    let received := r.allocate 20 (by decide) (by decide)
    let first := received.forward 8 (by decide)
    let second := first.forward 12 (by decide)
    received.claims = ⟨80, 20⟩ ∧ first.claims = ⟨72, 28⟩ ∧
      second.claims = ⟨60, 40⟩ ∧ second.stillToForward = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

end Obligations.Intercreditor
