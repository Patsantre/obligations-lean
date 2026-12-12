import Corporate.Transactions

/-! Соответствие заключаемого договора ранее данному согласию.
П. 3 ст. 46 и п. 5 ст. 45. Идентификатор варианта условий относится к целому
согласованному набору существенных условий. Фактическая одновременность и класс
аналогичных сделок установлены до расчёта. Суммы в общей денежной единице. -/
namespace Corporate.Approval
open Transactions

inductive Parties where
  | identified (counterparty : Person) (beneficiaries : List Person)
  | openAtTender
  | indeterminableAtConsent
  deriving Repr

structure PriceBand where
  minimum : Option Nat := none
  maximum : Option Nat := none
  deriving Repr, Inhabited

def PriceBand.contains (r : PriceBand) (actual : Nat) : Bool :=
  r.minimum.all (· ≤ actual) && r.maximum.all (actual ≤ ·)

structure Terms where
  subject : String
  price : PriceBand
  otherTerms : String
  deriving Repr

inductive Scope where
  | single
  | analogousSeries (classId : String)
  deriving Repr, Inhabited

structure InterestReason where
  person : Person
  ground : String
  deriving BEq, DecidableEq, Repr

structure Decision where
  adoptedOn : Nat
  expiresOn : Nat -- возможна подстановка consentExpiry
  parties : Parties
  variants : List Terms
  scope : Scope := .single
  mustAccompany : List String := []
  interested : List InterestReason := []
  deriving Repr

structure Contract where
  day : Nat
  counterparty : Person
  beneficiaries : List Person
  tender : Bool := false
  partiesWereIndeterminable : Bool := false
  subject : String
  price : Nat
  otherTerms : String
  analogyClass : String := ""
  simultaneous : List String := []
  interested : List InterestReason := []
  deriving Repr

private def sameSet [BEq α] (xs ys : List α) : Bool :=
  xs.all ys.contains && ys.all xs.contains

def Parties.matches (p : Parties) (c : Contract) : Bool :=
  match p with
  | .identified who beneficiaries => who == c.counterparty && sameSet beneficiaries c.beneficiaries
  | .openAtTender => c.tender
  | .indeterminableAtConsent => c.partiesWereIndeterminable

inductive Result where
  | covered | outsidePeriod | wrongParties | differentTerms
  | exhausted | differentSeries | missingCompanion | interestNotDisclosed
  deriving Repr, DecidableEq

/-- Вызов для ранее принятого решения. Число состоявшихся применений передаётся
из фактической истории; последующее одобрение проверяется отдельно. -/
def covers (d : Decision) (c : Contract) (priorUses : Nat) (alsoUnder45 : Bool) : Result := Id.run do
  if c.day < d.adoptedOn || d.expiresOn < c.day then return .outsidePeriod
  if !d.parties.matches c then return .wrongParties
  if !d.variants.any (fun v => v.subject == c.subject && v.price.contains c.price &&
      v.otherTerms == c.otherTerms) then return .differentTerms
  match d.scope with
  | .single => if priorUses > 0 then return .exhausted
  | .analogousSeries kind => if kind != c.analogyClass then return .differentSeries
  if !d.mustAccompany.all c.simultaneous.contains then return .missingCompanion
  if alsoUnder45 && (c.interested.isEmpty || !c.interested.all d.interested.contains) then
    return .interestNotDisclosed
  return .covered

private def offer : Decision := {
  adoptedOn := 10, expiresOn := 80, parties := .identified "Покупатель" [],
  variants := [
    {subject := "Терминал", price := {minimum := some 600}, otherTerms := "оплата сразу"},
    {subject := "Терминал", price := {minimum := some 650}, otherTerms := "рассрочка"}],
  mustAccompany := ["аренда склада"], interested := [⟨"А","супруга контролирует покупателя"⟩] }

private def sale : Contract := {
  day := 80, counterparty := "Покупатель", beneficiaries := [], subject := "Терминал",
  price := 600, otherTerms := "оплата сразу", simultaneous := ["аренда склада"],
  interested := [⟨"А","супруга контролирует покупателя"⟩] }

-- Условия альтернатив нельзя комбинировать. Минимум для рассрочки — 650.
example : covers offer sale 0 true = .covered ∧
    covers offer {sale with otherTerms := "рассрочка"} 0 true = .differentTerms ∧
    covers offer {sale with otherTerms := "рассрочка", price := 650} 0 true = .covered := by decide
example : covers offer {sale with day := 81} 0 true = .outsidePeriod ∧
    covers offer {sale with simultaneous := []} 0 true = .missingCompanion ∧
    covers {offer with interested := []} sale 0 true = .interestNotDisclosed ∧
    covers {offer with interested := []} sale 0 false = .covered := by decide
example : covers offer sale 1 true = .exhausted ∧
    covers {offer with scope := .analogousSeries "терминалы"} {sale with analogyClass := "терминалы"} 2 true = .covered ∧
    covers {offer with parties := .openAtTender} sale 0 true = .wrongParties := by decide

/-- Заведомо истекшее согласие не охватывает сделку при любых условиях договора. -/
theorem expired (d : Decision) (c : Contract) (uses : Nat) (interest : Bool) (h : d.expiresOn < c.day) :
    covers d c uses interest = .outsidePeriod := by simp [covers, h, Id.run]

/-- При общем голосовании по двум основаниям согласие ОСУ действительно
проходит оба порога. Работает для любых весов и обоих уставных повышений. -/
theorem both_majorities (n : Network) (votes : List Corporate.Voting.Ballot)
    (majorExtra interestExtra : Option Corporate.Voting.Quota)
    (valid : Corporate.Voting.validRoster votes = true)
    (eligible : (votes.filter (fun v => n.mayVoteOnInterest v.memberId)).isEmpty = false) :
    meetingResult ⟨.meeting,.meeting⟩ n votes majorExtra interestExtra = some true ↔
      Corporate.Voting.assess (.ordinary majorExtra) votes = .thresholdMet ∧
      Corporate.Voting.assess (.ordinary interestExtra)
        (votes.filter (fun v => n.mayVoteOnInterest v.memberId)) = .thresholdMet := by
  simp [meetingResult, valid, eligible, Id.run]

end Corporate.Approval
