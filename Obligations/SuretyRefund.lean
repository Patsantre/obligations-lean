import Obligations.SuretyNotice

/-! Пункт 2 ст. 366, п. 22 Пленума ВС РФ № 45. Последовательные расчёты
после выбора поручителем способа вернуть повторно уплаченную сумму. -/
namespace Obligations.Surety
variable {Id Party : Type}

inductive Remedy where
  | refundFromCreditor | recourseAgainstDebtor
  deriving DecidableEq

inductive RefundIssue where
  | posting (reason : NoticeIssue) | paymentNotYetMade | nothingRepeated
  | assessOrdinaryRestitution (awareness : PaymentAwareness)
  | earlierThanLastPayment | exceedsClaim
  deriving DecidableEq

inductive AdditionalLoss where
  | none
  /-- Установлены умышленные действия кредитора после прекращения долга,
  причинная связь и доказанный размер иных убытков должника. Сама
  повторная сумма в размер таких убытков не включается. -/
  | intentionalDoubleCollection (netLoss : Nat)

structure RefundAccount (Party : Type) where
  private mk ::
  creditor : Party
  debtor : Party
  surety : Party
  choice : Remedy
  repeated : Nat
  collectedBySurety : Nat
  recoveredByDebtor : Nat
  private onLoss : Nat
  private additional : AdditionalLoss
  lastPaymentOn : Nat
  private withinRepeat : collectedBySurety ≤ repeated
  private withinRecourse : recoveredByDebtor ≤ collectedBySurety

/-- В отсутствие специального выбора, предусмотренного для неизвещения,
обычную кондикцию и возможные возражения оценивают по её собственным
правилам. Избыток сверх вызванного первым платежом сюда не поступает. -/
def ConsecutivePayments.elect [DecidableEq Id] [DecidableEq Party] (p : ConsecutivePayments Id Party)
    (notice : PaymentNotice) (asOf : Nat) (choice : Remedy) (additional := AdditionalLoss.none) :
    Except RefundIssue (RefundAccount Party) := do
  if asOf < p.suretyPayment.day then throw .paymentNotYetMade
  let result ← p.post |>.mapError RefundIssue.posting
  if result.repeated = 0 then throw .nothingRepeated
  let aware := notice.awareness p.debtorPayment.day p.suretyPayment.day
  if aware != .uninformed then throw (.assessOrdinaryRestitution aware)
  let f := result.file
  return ⟨f.loan.creditor, f.loan.debtor, f.terms.surety, choice, result.repeated,
    0, 0, 0, additional, asOf, Nat.zero_le _, Nat.le_refl _⟩

inductive Collection where
  | creditorToSurety | debtorToSurety | creditorToDebtor | damagesToDebtor
  deriving DecidableEq

def RefundAccount.outstanding (a : RefundAccount Party) : Collection → Nat
  | .creditorToSurety => if a.choice = .refundFromCreditor then a.repeated - a.collectedBySurety else 0
  | .debtorToSurety => if a.choice = .recourseAgainstDebtor then a.repeated - a.collectedBySurety else 0
  | .creditorToDebtor => if a.choice = .recourseAgainstDebtor then a.collectedBySurety - a.recoveredByDebtor else 0
  | .damagesToDebtor =>
    if a.choice = .recourseAgainstDebtor && a.collectedBySurety > 0 then
      match a.additional with | .none => 0 | .intentionalDoubleCollection loss => loss - a.onLoss
    else 0

def RefundAccount.claim (a : RefundAccount Party) (which : Collection) :=
  let parties := match which with
    | .creditorToSurety => (a.creditor, a.surety)
    | .debtorToSurety => (a.debtor, a.surety)
    | .creditorToDebtor | .damagesToDebtor => (a.creditor, a.debtor)
  Money.paymentDuty parties.1 parties.2 id (a.outstanding which)

/-- Записывается фактическое погашение по выбранному требованию.
Само предъявление регрессного иска балансов не меняет. -/
def RefundAccount.collect (a : RefundAccount Party) (which : Collection) (day cash : Nat) :
    Except RefundIssue (RefundAccount Party) := do
  if day < a.lastPaymentOn then throw .earlierThanLastPayment
  if bad : a.outstanding which < cash then throw .exceedsClaim
  else
    match which with
    | .creditorToSurety | .debtorToSurety =>
      have bound : a.collectedBySurety + cash ≤ a.repeated := by
        have h := a.withinRepeat
        simp only [outstanding] at bad
        split at bad <;> omega
      return {a with
        collectedBySurety := a.collectedBySurety + cash
        withinRepeat := bound
        withinRecourse := Nat.le_trans a.withinRecourse (Nat.le_add_right ..)
        lastPaymentOn := day}
    | .creditorToDebtor =>
      have bound : a.recoveredByDebtor + cash ≤ a.collectedBySurety := by
        have h := a.withinRecourse
        simp only [outstanding] at bad
        split at bad <;> omega
      return {a with recoveredByDebtor := a.recoveredByDebtor + cash, withinRecourse := bound, lastPaymentOn := day}
    | .damagesToDebtor => return {a with onLoss := a.onLoss + cash, lastPaymentOn := day}

theorem noDoubleRecovery (a : RefundAccount Party) :
    a.collectedBySurety + a.outstanding .creditorToSurety + a.outstanding .debtorToSurety = a.repeated ∧
    a.recoveredByDebtor + a.outstanding .creditorToDebtor ≤ a.collectedBySurety := by
  have hs := a.withinRepeat
  have hd := a.withinRecourse
  cases k : a.choice <;> simp [RefundAccount.outstanding, k] <;> omega

theorem debtorRefundTracksRecourse (a : RefundAccount Party) (elected : a.choice = .recourseAgainstDebtor) :
    a.recoveredByDebtor + a.outstanding .creditorToDebtor = a.collectedBySurety := by
  have bound := a.withinRecourse
  simp only [RefundAccount.outstanding, elected, if_true]
  omega

end Obligations.Surety
