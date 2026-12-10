import Obligations.Basic

/-! Сарбаш, § 3, с. 24–29. Фиксируем одно обязательство и одного кредитора.
Тип Debtor перечисляет лиц на стороне должника. У каждого учитываем собственные
обстоятельства требования. Размер долга и последствия исполнения не моделируются. -/

namespace Obligations.SeveralDebtors

structure ClaimFacts where
  valid : Prop
  periodExpired : Prop
  limitationPleaded : Prop

/-- Два проверяемых препятствия к удовлетворению иска. Истечение срока
имеет значение при надлежащем заявлении о давности. Все прочие вопросы открыты. -/
def ClaimFacts.PassesTwoChecks (c : ClaimFacts) : Prop :=
  c.valid ∧ ¬ (c.periodExpired ∧ c.limitationPleaded)

inductive PersonalEvent where
  | invalidityEstablished
  | periodExpires
  | limitationPleaded

def PersonalEvent.apply (e : PersonalEvent) (c : ClaimFacts) : ClaimFacts :=
  match e with
  | .invalidityEstablished => { c with valid := False }
  | .periodExpires => { c with periodExpired := True }
  | .limitationPleaded => { c with limitationPleaded := True }

/-- Квалификация события как относящегося только к названному должнику —
предпосылка применения п. 1 ст. 308. Общий порок сделки требует отдельного анализа. -/
def record {Debtor : Type} [DecidableEq Debtor] (facts : Debtor → ClaimFacts)
    (affected : Debtor) (event : PersonalEvent) (d : Debtor) : ClaimFacts :=
  if d = affected then event.apply (facts d) else facts d

theorem otherDebtorUnchanged {Debtor : Type} [DecidableEq Debtor] (facts : Debtor → ClaimFacts)
    (affected other : Debtor) (different : other ≠ affected) (event : PersonalEvent) :
    record facts affected event other = facts other := by
  simp [record, different]

theorem invalidityDefeatsClaim (c : ClaimFacts) :
    ¬ (PersonalEvent.invalidityEstablished.apply c).PassesTwoChecks := by
  exact fun h => h.1

/-- По истечении срока требование проходит эти две проверки ровно в том случае,
когда оно действительно и сторона не заявила о давности. -/
theorem expiryEffect (c : ClaimFacts) :
    (PersonalEvent.periodExpires.apply c).PassesTwoChecks ↔
      c.valid ∧ ¬ c.limitationPleaded := by
  simp [PersonalEvent.apply, ClaimFacts.PassesTwoChecks]

/-- Заявление по истёкшему сроку препятствует удовлетворению иска,
а значение признака действительности требования остаётся прежним. -/
theorem pleadedExpiryPreservesValidity (c : ClaimFacts) (expired : c.periodExpired) :
    ¬ (PersonalEvent.limitationPleaded.apply c).PassesTwoChecks ∧
      ((PersonalEvent.limitationPleaded.apply c).valid ↔ c.valid) := by
  exact ⟨fun h => h.2 ⟨expired, trivial⟩, Iff.rfl⟩

/-- Требование ко второму должнику проходит проверки. У первого истёк срок,
и он заявил о давности по требованию к нему. Теперь исход проверок различается. -/
theorem defenceIsPersonal {Debtor : Type} [DecidableEq Debtor] (facts : Debtor → ClaimFacts)
    (first second : Debtor) (different : second ≠ first)
    (secondPasses : (facts second).PassesTwoChecks) :
    let afterExpiry := record facts first .periodExpires
    let afterPlea := record afterExpiry first .limitationPleaded
    ¬ (afterPlea first).PassesTwoChecks ∧ (afterPlea second).PassesTwoChecks := by
  dsimp only
  constructor
  · simp [record, PersonalEvent.apply, ClaimFacts.PassesTwoChecks]
  · simpa [record, different] using secondPasses

/-- С. 28. Должник обещал кредитору обеспечить поручительство названного лица.
Из этого обещания требование исполнить его принадлежит кредитору к должнику. -/
def promiseOfSurety {Party Act : Type} (debtor creditor named : Party)
    (obtainSuretyOf : Party → Act) : Obligation Party Act :=
  ⟨debtor, creditor, .perform (obtainSuretyOf named)⟩

theorem namingThirdPartyCreatesNoDutyForThem {Party Act : Type} (debtor creditor named : Party)
    (different : named ≠ debtor) (obtainSuretyOf : Party → Act) (requested : Content Act) :
    ¬ (promiseOfSurety debtor creditor named obtainSuretyOf).MatchesClaim creditor named requested := by
  intro claim
  exact different claim.2.1

end Obligations.SeveralDebtors
