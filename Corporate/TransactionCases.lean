import Corporate.Transactions
import Corporate.CompanyLaw

/-! Учебные дела, единица стоимости — миллион рублей, если не оговорено иное.
Отдельные участники и фирмы вымышлены. Все списки участников полные. -/
namespace Corporate.TransactionCases
open Transactions Voting

private def sale (price book : Nat) : MajorFacts :=
  ⟨some 1000, .property (.dispose price book) [], .significantScaleChange, false, false⟩

-- На дату продажи супруге директора А подконтролен покупатель. А также контролирует
-- участника Б. У самого Б нет должности или контроля в продавце.
private def network : Network := {
  issuer := "Продавец"
  officers := ["А"]
  relatives := [("Супруга", "А")]
  actors := ["Покупатель"]
  controls := [
    {holder := "Супруга", organization := "Покупатель", votes := 51, totalVotes := 100},
    {holder := "А", organization := "Б", appointsExecutive := true}] }

private def ballots : List Ballot := [⟨"А",60,.yes⟩, ⟨"Б",15,.yes⟩, ⟨"В",25,.absent⟩]
private def delegated : Delegation := ⟨true, true, true⟩

private def saleRoute (f : MajorFacts) (who : Option Applicant)
    (d : Delegation := {boardExists := true}) : Route :=
  -- В примерах компетенции цена и балансовая стоимость совпадают.
  route f network (ballots.map Ballot.memberId) {} .statutory {} (some false) who d (some f.exposure.value)

theorem sale_at_quarter : majorStatus (sale 249 249) = .belowThreshold ∧
    majorStatus (sale 249 250) = .major ∧ majorStatus (sale 250 249) = .major := by decide

example : majorStatus {(sale 800 800) with businessEffect := .ordinary} = .ordinary ∧
    majorStatus {(sale 800 800) with businessEffect := .unresolved} = .needsFacts ∧
    majorStatus {(sale 250 250) with assets := none} = .needsFacts ∧
    majorStatus {(sale 250 250) with assets := some 0} = .needsFacts := by decide

example : majorStatus {(sale 0 0) with exposure := .property (.buy 140) [.buy 110]} = .major ∧
    majorStatus {(sale 0 0) with exposure := .property (.license 249) []} = .belowThreshold ∧
    majorStatus {(sale 0 0) with exposure := .property (.triggeringAcquisition 251) []} = .major ∧
    majorStatus {(sale 0 0) with exposure := .periodicPayer 250} = .belowThreshold ∧
    majorStatus {(sale 0 0) with exposure := .periodicPayer 251} = .major := by decide

-- Общая цена и общая балансовая стоимость партии отчуждаемых объектов — по 220.
example : (Exposure.property (.dispose 180 40) [.dispose 40 180]).value = 220 ∧
    valuationWithDefaultClaims 240 15 false = 240 ∧ valuationWithDefaultClaims 240 15 true = 255 := by decide

example : majorStatus (sale 900 900) {soleMemberIsOnlyExecutive := true} = .excluded ∧
    majorStatus {(sale 900 900) with matchingApprovedPrecontract46 := true} = .excluded := by decide

example : network.interested "А" = true ∧ network.interested "Б" = false ∧
    network.mayVoteOnInterest "Б" = false ∧
    noticeRecipients network ["А","Б","В"] [] = ["Б","В"] := by decide

private def controlAt (votes : Nat) (publicHolder := false) : Control :=
  {holder := "К", organization := "П", votes, totalVotes := 100, publicHolder}

example : (controlAt 50).established = false ∧ (controlAt 51).established = true ∧
    (controlAt 100 true).established = false ∧
    ({controlAt 20 with appointsExecutive := true} : Control).established = true := by decide

-- 75 из 100 голосов подано за. Из 25 голосов, допущенных к специальному
-- голосованию, за не подано ни одного.
theorem same_roster_different_demand :
    meetingResult (saleRoute (sale 600 600) none) network ballots = some true ∧
    meetingResult (saleRoute (sale 600 600) (some .director)) network ballots = some false := by decide

example : saleRoute (sale 600 600) (some .director) {boardExists := false} = ⟨.meeting,.none⟩ ∧
    saleRoute (sale 600 600) (some .executive) {boardExists := false} = ⟨.meeting,.meeting⟩ := by decide

-- Ровно половина допускает передачу крупной сделки совету, свыше половины — ОСУ.
-- Заинтересованность по требованию в обоих случаях рассматривает ОСУ.
theorem split_bodies :
    saleRoute (sale 500 500) (some .director) delegated = ⟨.board,.meeting⟩ ∧
    saleRoute (sale 501 501) (some .director) delegated = ⟨.meeting,.meeting⟩ := by decide

example : interestBody .statutory .belowThreshold true delegated (some 100) (some 1000) = .board ∧
    interestBody .statutory .belowThreshold true delegated (some 101) (some 1000) = .meeting ∧
    majorBody {(sale 0 0) with exposure := .property (.grantUse 350) []} .major delegated = .meeting := by decide

example : boardInterestVote network [("А",.yes),("Г",.yes),("Д",.absent)] = some false ∧
    boardInterestVote network [("А",.yes),("Г",.yes),("Д",.yes)] = some true := by decide

-- Для требования созвать орган важен капитал. Для запроса документов и иска — голоса.
private def applicant := Applicant.members 1 100 9 1000
example : mayRequestConsent applicant = true ∧ mayRequestInformation applicant = false ∧
    mayRequestConsent (.members 9 1000 1 100) = false ∧ maySue (.members 9 1000 1 100) = true := by decide

example : smallDeal 1 1 1000 1 = some true ∧ smallDeal 1 2 1000 1 = some false ∧
    smallDeal 2 2 1000 10 = some false ∧ smallDeal 0 0 0 1 = none ∧
    noticeDue .disclosureOnly = some true ∧ interestBody .disclosureOnly .belowThreshold true delegated none none = .none := by decide

private def status (exc : InterestExceptions) (charter := Charter45.statutory) :=
  interestStatus network ["А"] charter {} exc (some false)
example : status {} = .excluded ∧ status {charterAllowsDemandWhenAllInterested := true} = .statutory ∧
    status {} .differentProcedure = .charterProcedure ∧ status {} .disapplied = .excluded := by decide

example : timelyNotice 10 25 = true ∧ timelyNotice 11 25 = false ∧ timelyNotice 11 25 10 = true ∧
    informationInTime 20 = true ∧ informationInTime 21 = false := by decide

example : consentContent ⟨true,false,true,true⟩ true = true ∧
    noticeContent ⟨true,false,true,true⟩ = false ∧ consentExpiry none (some 80) 365 = 80 ∧
    annualInterestReportReady true true true true false = false ∧ charter45Amendment ballots = false := by decide

example : majorChallenge .major .company true true true true = some false ∧
    interestChallenge .statutory .company true true true = some true ∧
    interestChallenge .statutory .company true true (harmPresumed true false false) = some false ∧
    interestChallenge .statutory .company true true (harmPresumed true true false) = some true ∧
    harmPresumed true true true = false := by decide

-- Доля самого общества уменьшает общий вес, с которым сравниваются голоса.
-- Участник, который воздержался, отличается от участника, голосовавшего против.
example : CompanyLaw.externalShares 100 10 = some 90 ∧ majority 46 90 = true ∧
    majority 46 100 = false ∧ CompanyLaw.buyoutOnResolution .majorTransaction .no true 45 = true ∧
    CompanyLaw.buyoutOnResolution .majorTransaction .abstained true 45 = false := by decide

end Corporate.TransactionCases
