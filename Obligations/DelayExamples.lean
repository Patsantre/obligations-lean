import Obligations.DelayMoney
import Obligations.DelayRemedies
import Obligations.SaleLifecycle

namespace Obligations.DelayExamples
open Delay Damages
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
open Subsidiary (Portion)
private def t (day : Nat) (order := 0) : Moment := ⟨day,order⟩
private def yes (day := 11) : Evidence := .decided true (t day)
private def no (day := 11) : Evidence := .decided false (t day)
private def sale : Sale String String := ⟨"продавец","покупатель","станок № 8",8000⟩
private def dated (h := PerformanceHistory.pending) : DatedDuty String (SaleAct String) := ⟨sale.delivery,10,h⟩
private def machine : Case String String := {
  schedule := Schedule.ofDatedDuty "поставка" "станок" "просрочка" (dated .pending) (t 1) (t 31)}
private def r := machine.schedule.ref
private def one : Portion := ⟨0,1⟩
private def loading : Barrier String String := {
  ref := r,id := "разнарядка",actor := sale.buyer,receivesAs := .creditor,part := one,starts := t 11,
  established := yes,ends := some (t 14,yes 14),ground := .missingAct (.agreement "отгрузка") yes yes,
  otherwiseAble := yes,preventsPerformance := yes}
private def held (x := loading) := {machine with barriers := [x]}
private def snapshot (c : Case String String) (day : Nat) (asOf := t 30) :=
  (c.position c.whole (t day) asOf).map (fun p => (p.outstanding,p.pastDue,p.creditorDefault,p.debtorDelay))
private def n (x : Nat) := Bounds.mk x x
example :
    snapshot machine 10 = .ok (1,0,n 0,n 0) ∧
    snapshot machine 11 = .ok (1,1,n 0,n 1) ∧
    snapshot (held loading) 12 = .ok (1,1,n 1,n 0) ∧
    snapshot (held loading) 14 = .ok (1,1,n 0,n 1) :=
  ⟨rfl,rfl,rfl,rfl⟩

example :
    snapshot (held {loading with otherwiseAble := no}) 12 = .ok (1,1,n 0,n 1) ∧
    snapshot (held {loading with otherwiseAble := .pending}) 12 = .ok (1,1,⟨0,1⟩,⟨0,1⟩) ∧
    snapshot (held {loading with ends := some (t 14,yes 19)}) 15 (t 16) = .ok (1,1,⟨0,1⟩,⟨0,1⟩) ∧
    snapshot (held {loading with actor := "посторонний"}) 12 = .ok (1,1,n 0,n 1) :=
  ⟨rfl,rfl,rfl,rfl⟩

example :
    snapshot (held {loading with preventsPerformance := no}) 12 = .ok (1,1,n 1,n 1) ∧
    snapshot {machine with barriers := [loading,loading]} 12 = snapshot (held loading) 12 ∧
    snapshot {machine with barriers := [loading,{loading with otherwiseAble := no}]} 12 = .error (.conflictingEntry loading.id) :=
  ⟨rfl,(show snapshot {machine with barriers := [loading,loading]} 12 = .ok (1,1,n 1,n 0) from rfl).trans
    (show snapshot (held loading) 12 = .ok (1,1,n 1,n 0) from rfl).symm,rfl⟩

private def paper (p : Paper) := held {loading with ground := .paper p}
private def outsourced (known : ThirdPartyPayment.Circumstance) : ThirdPartyPayment.Offer313 :=
  ⟨.nonmonetary,known,.absent,false,true⟩
example :
    snapshot (paper (.receipt yes yes no)) 12 = .ok (1,1,n 1,n 0) ∧
    snapshot (paper (.receipt yes yes yes)) 12 = .ok (1,1,n 0,n 1) ∧
    snapshot (paper (.debtInstrument yes yes yes no)) 12 = .ok (1,1,n 1,n 0) ∧
    snapshot (paper (.debtInstrument yes no no yes)) 12 = .ok (1,1,n 1,n 0) ∧
    snapshot (paper (.debtInstrument yes no no no)) 12 = .ok (1,1,n 0,n 1) ∧
    snapshot (held {loading with ground := .refusedTender no yes}) 12 = .ok (1,1,n 0,n 1) ∧
    snapshot (held {loading with ground := .thirdPartyTender "перевозчик" (outsourced .creditorKnewOrShouldKnow) yes yes}) 12 =
      .ok (1,1,n 1,n 0) ∧
    snapshot (held {loading with ground := .thirdPartyTender "перевозчик" (outsourced .existsButNotKnowable) yes yes}) 12 =
      .ok (1,1,n 0,n 1) := by repeat' first | apply And.intro | rfl

private def fault : Responsibility.Case String String := ⟨r,fun _ =>
  {wrongful := yes,inBusiness := no,grade := some (t 15,.ordinaryNegligence)},some (t 27)⟩
private def lost (day : Nat) : EndOfPerformance String String := ⟨r,"гибель вещи",t day,one,.impossibleInKind,yes day⟩
private def stolen (day : Nat) := {machine with ends := [lost day]}
private def damages : File String String := {
  ref := r,market := {place := "Тула",currency := "рубль"},completeThrough := t 31,
  heads := [⟨"аренда замены",t 12,yes 12,.actual (.established 900 (t 12))⟩,
            ⟨"окончательное неполучение",t 16,yes 16,.actual (.established 4000 (t 16))⟩],
  receipts := [⟨r,"выплата","рубль",t 20,t 20,.paidDamages,1000⟩]}
private def link (which : String) (cause : Cause) : Link String := ⟨.head which,one,cause,yes 16⟩
private def rent := link "аренда замены" (.delay (t 11 1))
private def risk (start event : Moment) := link "окончательное неполучение"
  (.accidentalImpossibility start event (yes event.day) (yes event.day))
private def amount (c : Case String String) (event : Nat) (witness := t 11 1) :=
  (c.debtorAward fault damages [rent,rent,risk witness (t event)] (t 25) (t 30) Prod.mk).map (·.damages)
example :
    amount (stolen 15) 15 = .ok 3900 ∧ amount (stolen 9) 9 = .ok 0 ∧
    snapshot (stolen 15) 16 = .ok (0,0,n 0,n 0) ∧
    amount {(stolen 15) with barriers := [loading]} 15 = .ok 0 ∧
    amount {(stolen 15) with barriers := [loading]} 15 (t 14 1) = .ok 3000 ∧
    (stolen 15).continuouslyLate one (t 15) (t 15) (t 30) = .ok (some false) ∧
    (held {loading with starts := t 12,ends := some (t 13,yes 13)}).continuouslyLate
      one (t 11) (t 15) (t 30) = .ok (some false) := by
  repeat' first | apply And.intro | rfl

private def notice : PerformanceAfterLiability.Refusal String String :=
  ⟨⟨r.contract,r.duty⟩,r.creditor,r.debtor,t 13 1,.decided true (t 13 1),yes 13⟩
private def decideNotice (c : Case String String) (when := t 11 1) (msg := notice) :=
  c.refusal one when msg (t 23) (t 30)
private def delivered := {machine with
  schedule := Schedule.ofDatedDuty r.contract r.duty r.episode (dated (.fulfilled ⟨13,true⟩)) (t 1) (t 31) 0}
private def matter : PerformanceAfterLiability.Matter String String (SaleAct String) := {
  contract := r.contract,principalDuty := r.duty,
  performance := sale.deliveryCase 10 23 .pending ⟨True,False,False⟩ (fun _ => False) False,
  breach := ⟨r,.liable⟩,failure := .improper,understood := yes,coversPerformance := yes,
  file := {damages with receipts := []},
  sanction := {
    ref := r,currency := "рубль",incident := ⟨r.duty,r.debtor,r.creditor,.contract,fun _ => some 0,fun _ => .liable⟩,
    throughDay := 23},refusal := some notice}
example :
    decideNotice machine = .ok true ∧ decideNotice (held loading) = .ok false ∧
    decideNotice delivered = .ok false ∧ decideNotice machine (t 11 1) {notice with delayDefeatedPurpose := no} = .ok false ∧
    decideNotice machine (t 11 1) {notice with effectiveNotice := .pending} = .error .receiptOfNotice ∧
    machine.performanceStatus matter (t 11) (t 23) (t 30) = .ok (.released .refusal) ∧
    (held loading).performanceStatus matter (t 11) (t 23) (t 30) = .ok .retained ∧
    (machine.withRefusal "отказ" one (t 11) notice (t 23) (t 30)).map (fun c => snapshot c 14) =
      .ok (.ok (0,0,n 0,n 0)) := by repeat' first | apply And.intro | rfl

example : (do
    let c ← machine.withRefusal "отказ" one (t 11) notice (t 23) (t 29)
    let again ← c.withRefusal "отказ" one (t 11) notice (t 23) (t 30)
    return (again.ends.length, ← again.performanceStatus matter (t 11) (t 23) (t 30))) =
    Except.ok (1, PerformanceAfterLiability.Status.released .refusal) := by rfl

private def representative := {loading with
  actor := "склад покупателя",
  receivesAs := .representative "склад покупателя" (.agreement "поручение на приёмку") yes,
  ground := .refusedTender yes yes}
private def backRef : Ref String String := ⟨r.contract,r.duty,"простой и хранение",r.creditor,r.debtor,t 11⟩
private def costs : File String String := {
  ref := backRef,market := {place := "Тула",currency := "рубль"},completeThrough := t 31,
  heads := [⟨"расходы на хранение",t 13,yes 14,.actual (.established 1200 (t 14))⟩],
  receipts := [⟨backRef,"возмещение","рубль",t 18,t 18,.paidDamages,300⟩]}
private def counter (c : Case String String) (own agent : Evidence) (closed := some (t 25)) :=
  (c.creditorAward backRef.episode [loading.id] one (t 11) (t 23) (t 30)
    ⟨own,fun _ => agent,closed⟩ costs Prod.mk).map Award.damagesDuty
example :
    counter (held representative) (yes 20) .pending = .ok (some ⟨r.creditor,r.debtor,.perform ("рубль",900)⟩) ∧
    counter (held representative) (yes 20) (yes 20) = .ok none ∧
    counter (held representative) .pending .pending none = .error .liabilityEvidence ∧
    counter (held {representative with otherwiseAble := no}) .pending .pending = .ok none ∧
    snapshot (held representative) 12 = .ok (1,1,n 1,n 0) := by repeat' first | apply And.intro | rfl

end Obligations.DelayExamples
