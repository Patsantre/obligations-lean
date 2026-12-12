import Audit.JointComposition
import Obligations.AssignmentWarrantyRemedies
import Audit.PersonalDefenceConsistency

namespace Obligations.Audit.WarrantyClaims
open ClaimTransfer.Warranty Consistency
open Surety (Moment)

private theorem payment_claim (seller buyer claimant respondent : P) (item : I) (amount : Nat) (requested : Content (I × Nat)) :
    (∃ o, Money.paymentDuty seller buyer (fun n => (item,n)) amount = some o ∧
      o.MatchesClaim claimant respondent requested) ↔
      amount ≠ 0 ∧ claimant = buyer ∧ respondent = seller ∧ requested = .perform (item,amount) := by
  by_cases zero : amount = 0 <;> simp [Money.paymentDuty,zero,Obligation.MatchesClaim]

/-- Точное содержание каждого из требований главы 1 для одной сверенной
выписки главы 4. При нулевом остатке соответствующая обязанность отсутствует. -/
theorem claims_exact [DecidableEq K] [DecidableEq P] [DecidableEq I] (c : Case K P I) (d : Remedies K P I)
    (cut known : Moment) (r : Recovery I) (read : c.recovery d cut known = .ok r) :
    ∃ duties, c.recoveryDuties d cut known = .ok duties ∧ ∀ claimant respondent requested,
      ((∃ o, duties.1 = some o ∧ o.MatchesClaim claimant respondent requested) ↔
        ∃ item, r.returnItem = some item ∧ r.returnDue ≠ 0 ∧ claimant = c.book.contract.assignee ∧
          respondent = c.book.contract.assignor ∧ requested = .perform (item,r.returnDue)) ∧
      ((∃ o, duties.2 = some o ∧ o.MatchesClaim claimant respondent requested) ↔
        r.lossDue ≠ 0 ∧ claimant = c.book.contract.assignee ∧ respondent = c.book.contract.assignor ∧
          requested = .perform (r.lossCurrency,r.lossDue)) := by
  refine ⟨_,by simp only [Case.recoveryDuties,read,Except.map]; rfl,?_⟩
  intro claimant respondent requested
  refine ⟨?_,payment_claim ..⟩
  cases h : r.returnItem with
  | none => simp [Recovery.duties,h]
  | some item => simpa [Recovery.duties,h] using
      payment_claim c.book.contract.assignor c.book.contract.assignee claimant respondent item r.returnDue requested

/-- Личная защита проверяется по отдельно индивидуализированной обязанности
перед приобретателем. Другие обязанности этого же лица могут иметь иной предмет. -/
theorem personal_checks [DecidableEq P] (o : Obligation P A) (cut known : Moment)
    (current : known.before cut = false) (facts : P → SeveralDebtors.ClaimFacts)
    (affected : P) (event : SeveralDebtors.PersonalEvent) (contents : P → Content A)
    (same : contents o.debtor = o.content) :
    let a : Assessment (PersonalDefenceConsistency.History P A) Unit :=
      ⟨⟨o.creditor,contents,facts,affected,event⟩,cut,known,()⟩
    ∃ result, Composition.Witness (PersonalDefenceConsistency.model P A) a result ∧
      ∀ claimant requested, result ⟨claimant,o.debtor,requested⟩ ↔
        o.MatchesClaim claimant o.debtor requested ∧
        (SeveralDebtors.record facts affected event o.debtor).PassesTwoChecks := by
  dsimp only
  obtain ⟨result,w⟩ := PersonalDefenceConsistency.personalDefence_realizable P A
    ⟨⟨o.creditor,contents,facts,affected,event⟩,cut,known,()⟩ current
  refine ⟨result,w,?_⟩
  intro claimant requested
  have observed := w.1 ⟨claimant,o.debtor,requested⟩
  change result _ ↔ (Obligation.mk o.debtor o.creditor (contents o.debtor)).MatchesClaim _ _ _ ∧ _ at observed
  simpa only [Obligation.MatchesClaim,same,SeveralDebtors.record] using observed

theorem recovery_personal_checks [DecidableEq K] [DecidableEq P] [DecidableEq I]
    (c : Case K P I) (d : Remedies K P I) (cut known : Moment) (current : known.before cut = false)
    (duties) (run : c.recoveryDuties d cut known = .ok duties)
    (o : Obligation P (I × Nat)) (selected : duties.1 = some o ∨ duties.2 = some o)
    (facts : P → SeveralDebtors.ClaimFacts) (affected : P) (event : SeveralDebtors.PersonalEvent)
    (contents : P → Content (I × Nat)) (same : contents o.debtor = o.content) :
    o.debtor = c.book.contract.assignor ∧ o.creditor = c.book.contract.assignee ∧
    ∃ result, Composition.Witness (PersonalDefenceConsistency.model P (I × Nat))
      ⟨⟨o.creditor,contents,facts,affected,event⟩,cut,known,()⟩ result ∧
      ∀ claimant requested, result ⟨claimant,o.debtor,requested⟩ ↔
        o.MatchesClaim claimant o.debtor requested ∧
        (SeveralDebtors.record facts affected event o.debtor).PassesTwoChecks := by
  cases h : c.recovery d cut known with
  | error => simp [Case.recoveryDuties,h,Except.map] at run
  | ok r =>
    obtain ⟨actual,observed,claims⟩ := claims_exact c d cut known r h
    rw [run] at observed
    cases observed
    obtain ⟨price,loss⟩ := claims o.creditor o.debtor o.content
    have self : o.MatchesClaim o.creditor o.debtor o.content := ⟨rfl,rfl,rfl⟩
    have parties : o.debtor = c.book.contract.assignor ∧ o.creditor = c.book.contract.assignee := by
      rcases selected with paid | damaged
      · obtain ⟨_,_,_,buyer,seller,_⟩ := price.mp ⟨o,paid,self⟩
        exact ⟨seller,buyer⟩
      · obtain ⟨_,buyer,seller,_⟩ := loss.mp ⟨o,damaged,self⟩
        exact ⟨seller,buyer⟩
    exact ⟨parties.1,parties.2,personal_checks o cut known current facts affected event contents same⟩

/-- Даже при совпадении обеих обязанностей факты личной защиты могут различаться.
На одном срезе существуют две согласованные с этими фактами оценки того же запроса. -/
theorem equal_recovery_separate_checks [DecidableEq K] [DecidableEq P] [DecidableEq I]
    (c : Case K P I) (d : Remedies K P I) (cut known : Moment) (current : known.before cut = false)
    (o : Obligation P (I × Nat)) (run : c.recoveryDuties d cut known = .ok (some o,some o))
    (price losses : P → SeveralDebtors.ClaimFacts) (affected : P) (event : SeveralDebtors.PersonalEvent)
    (priceFails : ¬ (SeveralDebtors.record price affected event o.debtor).PassesTwoChecks)
    (lossPasses : (SeveralDebtors.record losses affected event o.debtor).PassesTwoChecks) :
    let assessment := fun facts : P → SeveralDebtors.ClaimFacts =>
      (⟨⟨o.creditor,fun _ => o.content,facts,affected,event⟩,cut,known,()⟩ :
        Assessment (PersonalDefenceConsistency.History P (I × Nat)) Unit)
    ∃ p l, Composition.Witness (PersonalDefenceConsistency.model P (I × Nat)) (assessment price) p ∧
      Composition.Witness (PersonalDefenceConsistency.model P (I × Nat)) (assessment losses) l ∧
      ¬ p ⟨o.creditor,o.debtor,o.content⟩ ∧ l ⟨o.creditor,o.debtor,o.content⟩ := by
  obtain ⟨_,_,p,pw,pc⟩ := recovery_personal_checks c d cut known current _ run o
    (.inl rfl) price affected event (fun _ => o.content) rfl
  obtain ⟨_,_,l,lw,lc⟩ := recovery_personal_checks c d cut known current _ run o
    (.inr rfl) losses affected event (fun _ => o.content) rfl
  exact ⟨p,l,pw,lw,fun h => priceFails ((pc _ _).mp h).2,
    (lc _ _).mpr ⟨⟨rfl,rfl,rfl⟩,lossPasses⟩⟩

/-- Основание относится к итоговому требованию. Отдельные документы о расходах
уже учтены при исчислении совокупного остатка убытков. -/
inductive Ground where | refund | damages

def Ground.duty (g : Ground) (pair : Option (Obligation P A) × Option (Obligation P A)) :=
  match g with
  | .refund => pair.1
  | .damages => pair.2

/-- Итог на одном срезе для каждого основания и каждого запроса, включая
запрос к постороннему лицу и случай полностью погашенного остатка. -/
def accepts [DecidableEq P] (pair : Option (Obligation P A) × Option (Obligation P A))
    (facts : Ground → P → SeveralDebtors.ClaimFacts) (affected : Ground → P)
    (event : Ground → SeveralDebtors.PersonalEvent) (g : Ground)
    (q : PersonalDefenceConsistency.Claim P A) : Prop :=
  ∃ o, g.duty pair = some o ∧ o.MatchesClaim q.claimant q.respondent q.requested ∧
    (SeveralDebtors.record (facts g) (affected g) (event g) q.respondent).PassesTwoChecks

theorem recovery_answer_exact [DecidableEq K] [DecidableEq P] [DecidableEq I]
    (c : Case K P I) (d : Remedies K P I) (cut known : Moment) (current : known.before cut = false)
    (pair) (run : c.recoveryDuties d cut known = .ok pair)
    (facts : Ground → P → SeveralDebtors.ClaimFacts) (affected : Ground → P)
    (event : Ground → SeveralDebtors.PersonalEvent) (g : Ground) :
    (g.duty pair = none → ∀ q, ¬ accepts pair facts affected event g q) ∧
    ∀ o, g.duty pair = some o →
      ∃ result, Composition.Witness (PersonalDefenceConsistency.model P (I × Nat))
        ⟨⟨o.creditor,fun _ => o.content,facts g,affected g,event g⟩,cut,known,()⟩ result ∧
        ∀ q, accepts pair facts affected event g q ↔ q.respondent = o.debtor ∧ result q := by
  constructor
  · intro absent q
    simp [accepts,absent]
  · intro o present
    have selected : pair.1 = some o ∨ pair.2 = some o := by
      cases g with
      | refund => exact Or.inl present
      | damages => exact Or.inr present
    obtain ⟨_,_,result,w,checked⟩ := recovery_personal_checks c d cut known current pair run o selected
      (facts g) (affected g) (event g) (fun _ => o.content) rfl
    refine ⟨result,w,?_⟩
    rintro ⟨claimant,respondent,requested⟩
    by_cases same : respondent = o.debtor
    · subst respondent
      simpa [accepts,present] using (checked claimant requested).symm
    · simp [accepts,present,Obligation.MatchesClaim,same]

/-- Характеризация общего ответа непосредственно через числовые остатки
сверенной выписки, участников договора и факты по выбранному основанию. -/
theorem recovery_amount_answer [DecidableEq K] [DecidableEq P] [DecidableEq I]
    (c : Case K P I) (d : Remedies K P I) (cut known : Moment)
    (r : Recovery I) (read : c.recovery d cut known = .ok r)
    (facts : Ground → P → SeveralDebtors.ClaimFacts) (affected : Ground → P)
    (event : Ground → SeveralDebtors.PersonalEvent) :
    ∃ pair, c.recoveryDuties d cut known = .ok pair ∧ ∀ g q,
      accepts pair facts affected event g q ↔
        q.claimant = c.book.contract.assignee ∧ q.respondent = c.book.contract.assignor ∧
        (SeveralDebtors.record (facts g) (affected g) (event g) q.respondent).PassesTwoChecks ∧
        match g with
        | .refund => ∃ item, r.returnItem = some item ∧ r.returnDue ≠ 0 ∧ q.requested = .perform (item,r.returnDue)
        | .damages => r.lossDue ≠ 0 ∧ q.requested = .perform (r.lossCurrency,r.lossDue) := by
  obtain ⟨pair,computed,claims⟩ := claims_exact c d cut known r read
  refine ⟨pair,computed,?_⟩
  intro g q
  obtain ⟨price,loss⟩ := claims q.claimant q.respondent q.requested
  cases g with
  | refund =>
    constructor
    · rintro ⟨o,h,m,ok⟩
      obtain ⟨i,item,n,buyer,seller,act⟩ := price.mp ⟨o,h,m⟩
      exact ⟨buyer,seller,ok,i,item,n,act⟩
    · rintro ⟨buyer,seller,ok,i,item,n,act⟩
      obtain ⟨o,h,m⟩ := price.mpr ⟨i,item,n,buyer,seller,act⟩
      exact ⟨o,h,m,ok⟩
  | damages =>
    constructor
    · rintro ⟨o,h,m,ok⟩
      obtain ⟨n,buyer,seller,act⟩ := loss.mp ⟨o,h,m⟩
      exact ⟨buyer,seller,ok,n,act⟩
    · rintro ⟨buyer,seller,ok,n,act⟩
      obtain ⟨o,h,m⟩ := loss.mpr ⟨n,buyer,seller,act⟩
      exact ⟨o,h,m,ok⟩

end Obligations.Audit.WarrantyClaims
