import Obligations.PerformanceAfterLiability
import Obligations.CoverDamageExamples
import Obligations.SaleLifecycle

namespace Obligations.PerformanceAfterLiabilityExamples
open Damages Damages.PerformanceAfterLiability
open Surety (Moment)
private def d (day : Nat) : Moment := ⟨day,24⟩
private def yes (day : Nat) := ClaimTransfer.Statutory.Evidence.decided true (d day)
private def sale : Sale String String := ⟨"продавец","покупатель","станок",1000⟩
private def delivery := "передача станка"
private def target : Target String := ⟨"продажа",delivery⟩
private def court (day : Nat) :=
  sale.deliveryCase 10 day .pending ⟨True,False,False⟩ (fun _ => False) False
private def saleCase (failure : Failure) (subject : String) : Matter String String (SaleAct String) :=
  let r : Ref String String := ⟨target.contract,subject,"нарушение договора",sale.seller,sale.buyer,d 11⟩
  let incident : Penalty.Incident String String :=
    ⟨subject,sale.seller,sale.buyer,.contract,(fun day => if day == 11 then some 1000 else none),fun _ => .liable⟩
  {contract := target.contract,principalDuty := delivery,performance := court 20,breach := ⟨r,.liable⟩,failure,
   understood := yes 11,coversPerformance := yes 15,
   file := {
     ref := r,market := {place := "Москва",currency := "рубль"},completeThrough := d 31,
     heads := [⟨"потери",d 12,yes 12,.actual (.established 500 (d 12))⟩]},
   sanction := {ref := r,currency := "рубль",incident,throughDay := 11,clause := some {
     debtId := subject,form := .signedDocument,agreedForThisBreach := true,tariff := {fine := 100}}}}
private def receipt (m : Matter String String α) (c : Credit String) (key : String) (day n : Nat) :
    Receipt String String := ⟨m.file.ref,key,m.file.market.currency,d day,d day,c,n⟩
private def payments (m : Matter String String α) (fine loss : Nat) :=
  {m with file := {m.file with receipts := [receipt m .paidPenalty "штраф" 15 fine,
     receipt m .paidDamages "убытки" 18 loss]}}
private def total := payments (saleCase .total delivery) 100 400
private def guarantee := payments (saleCase .improper "предоставить независимую гарантию") 100 400
private def atDay (m : Matter String String α) (day := 20) :=
  ({m with performance := {m.performance with asOf := day}}).status (d day) (d 30)
private def kept : Except (PerformanceAfterLiability.Issue String) Status := .ok .retained
private def closed (why : Reason) : Except (PerformanceAfterLiability.Issue String) Status := .ok (.released why)
private def special (effect : Effect) : Special String :=
  ⟨target,.agreement "последствия денежного удовлетворения",effect,yes 10⟩
example :
    atDay guarantee = kept ∧
    atDay total 15 = kept ∧
    atDay total 18 = closed .compensation ∧
    atDay (payments total 100 399) = kept ∧
    atDay (payments total 99 400) = kept ∧
    atDay {total with coversPerformance := .decided false (d 18)} = kept ∧
    atDay {total with coversPerformance := .pending} = .error .coverage ∧
    atDay {total with special := some (special .keep)} = kept ∧
    atDay {guarantee with special := some (special .release)} = closed .compensation ∧
    atDay {total with
           file := {total.file with heads := [],receipts := []},
           sanction := {total.sanction with clause := none}} = kept := by
  repeat' first | apply And.intro | rfl

private def awardAndStatus (finePaid lossPaid : Nat) :=
  let m := payments total finePaid lossPaid
  let award := PenaltyRecovery.award m.file m.breach m.sanction m.lossRule
    (m.lossChoices.getD ⟨m.file.completeThrough,[]⟩) (d 20) (d 30) Prod.mk
  (award.map (fun v => (v.penalty,v.damages)),atDay m)

-- Избыток по зачётной неустойке уменьшает непогашенные убытки в том
-- же расчёте, который определяет судьбу обязанности передать станок.
example : awardAndStatus 100 399 = (.ok (0,1),kept) ∧
    awardAndStatus 99 400 = (.ok (1,0),kept) ∧
    awardAndStatus 101 399 = (.ok (0,0),closed .compensation) ∧
    awardAndStatus 99 401 = (.ok (0,0),closed .compensation) :=
  ⟨rfl,rfl,rfl,rfl⟩

private def lossOnlySnapshot (paid : Nat) (limit : Limit := .full)
    (terms : Option (LimitTerms String String) := none) (repair : Nat := 100) :=
  let base := {total with sanction := {total.sanction with clause := none}}
  let restored := receipt base (.restored "потери") "ремонт" 15 repair
  let payment := receipt base .paidDamages "возмещение" 18 paid
  let m := {base with file := {base.file with limit, limitTerms := terms, receipts := [restored,payment,payment]}}
  let award := PenaltyRecovery.award m.file m.breach m.sanction m.lossRule
    (m.lossChoices.getD ⟨m.file.completeThrough,[]⟩) (d 20) (d 30) Prod.mk
  (m.compensationBalances m.file (d 20) (d 30),award.map (fun v => (v.penalty,v.damages)),atDay m)

example :
    lossOnlySnapshot 399 = (.ok (.payable (.ok 0) (.ok 1)),.ok (0,1),kept) ∧
    lossOnlySnapshot 400 = (.ok (.payable (.ok 0) (.ok 0)),.ok (0,0),closed .compensation) :=
  ⟨rfl,rfl⟩

example :
    lossOnlySnapshot 249 (.byLaw 250) = (.ok (.payable (.ok 0) (.ok 1)),.ok (0,1),kept) ∧
    lossOnlySnapshot 250 (.byLaw 250) = (.ok (.payable (.ok 0) (.ok 0)),.ok (0,0),closed .compensation) ∧
    lossOnlySnapshot 0 (.byLaw 0) = (.ok (.payable (.ok 0) (.ok 0)),.ok (0,0),kept) :=
  ⟨rfl,rfl,rfl⟩

example :
    lossOnlySnapshot 0 .full none 499 = (.ok (.payable (.ok 0) (.ok 1)),.ok (0,1),kept) ∧
    lossOnlySnapshot 0 .full none 500 = (.ok (.payable (.ok 0) (.ok 0)),.ok (0,0),closed .compensation) :=
  ⟨rfl,rfl⟩

private def contractLimit (consumer : Bool) : LimitTerms String String :=
  let no := ClaimTransfer.Statutory.Evidence.decided false (d 15)
  let clause : CapClause String := ⟨"предел сторон",d 5,250,no,.decided consumer (d 15),no,no,none⟩
  ⟨total.file.ref,some ⟨"законный предел",false,some 350⟩,some clause⟩

example :
    lossOnlySnapshot 250 .full (some (contractLimit false)) =
      (.ok (.payable (.ok 0) (.ok 0)),.ok (0,0),closed .compensation) ∧
    lossOnlySnapshot 250 .full (some (contractLimit true)) =
      (.ok (.payable (.ok 0) (.ok 100)),.ok (0,100),kept) :=
  ⟨rfl,rfl⟩

-- Тот же покупатель вправе получить от того же продавца тот же станок
-- после расчёта за непредоставление отдельной гарантии.
example : guarantee.MayDemand (d 20) (d 30) sale.buyer sale.seller (.perform (.transferOwnership sale.item)) := by
  refine ⟨.retained,rfl,rfl,⟨rfl,rfl,rfl⟩,⟨by decide,True.intro⟩,?_⟩
  rintro ⟨_,h⟩
  exact h

private def notice : Refusal String String := ⟨target,sale.buyer,sale.seller,d 17,yes 17,yes 16⟩
private def delivered := {guarantee with
  performance := sale.deliveryCase 10 20 (.fulfilled ⟨14,true⟩) ⟨True,False,False⟩ (fun _ => False) False}
example : atDay delivered = kept ∧
    ¬ delivered.MayDemand (d 20) (d 30) sale.buyer sale.seller (.perform (.transferOwnership sale.item)) ∧
    ¬ delivered.MayDemand (d 20) (d 30) sale.seller sale.buyer (.perform (.transferOwnership sale.item)) := by
  refine ⟨rfl,?_,?_⟩
  · rintro ⟨_,_,_,h⟩
    have impossible : 20 < 14 := h.2.1.2
    omega
  · rintro ⟨_,_,_,h⟩
    have impossible : sale.seller = sale.buyer := h.1.1
    exact (by decide : sale.seller ≠ sale.buyer) impossible

private def unpaid := saleCase .improper delivery
private def refused := {unpaid with refusal := some notice}
example :
    atDay refused 16 = kept ∧
    atDay refused 17 = closed .refusal ∧
    atDay {unpaid with refusal := some {notice with byParty := sale.seller}} = kept ∧
    atDay {unpaid with refusal := some {notice with target := ⟨"другой договор",delivery⟩}} = kept ∧
    atDay {unpaid with refusal := some {notice with delayDefeatedPurpose := .decided false (d 17)}} = kept ∧
    atDay {unpaid with refusal := some {notice with delayDefeatedPurpose := .pending}} = .error .lossOfInterest ∧
    atDay {refused with understood := .pending} = closed .refusal := by
  repeat' first | apply And.intro | rfl

private def payInstead : Substitute String := ⟨target,d 13,yes 13,100,by decide,["штраф"]⟩
private def exclusive : PenaltyRecovery.Terms String String :=
  ⟨unpaid.file.ref,.agreement "исключительный штраф",.exclusive,yes 10⟩
private def boughtOut := {payments unpaid 100 0 with substitute := some payInstead}
example :
    atDay {payments unpaid 100 0 with lossRule := some exclusive} = kept ∧
    atDay boughtOut 14 = kept ∧
    atDay boughtOut 15 = closed .agreedSubstitute ∧
    atDay (payments boughtOut 99 0) = kept ∧
    atDay {boughtOut with substitute := some {payInstead with payments := ["иной платёж"]}} = kept ∧
    atDay {boughtOut with substitute := some {payInstead with agreed := d 16}} = kept ∧
    atDay {boughtOut with refusal := some {notice with effectiveNotice := .pending}} = closed .agreedSubstitute := by
  repeat' first | apply And.intro | rfl

-- То же юридическое прекращение подряда, которое в § 2 открывает расчёт
-- по замещающим сделкам, прекращает требование о четырёх оставшихся секциях.
private def ending := CoverDamageExamples.endWork
private def work : Matter String String String :=
  let r := ending.ref
  let duty : Obligation String String := ⟨r.debtor,r.creditor,.perform "сдать четыре оставшиеся секции"⟩
  {contract := r.contract,principalDuty := r.duty,performance := ⟨⟨duty,20,.pending⟩,24,
     ⟨True,False,False⟩,fun _ => False,False⟩,breach := ⟨r,.liable⟩,failure := .improper,
   understood := yes 21,coversPerformance := .pending,ending := some ending,
   file := {ref := r,market := {place := "Тула",currency := "рубль"},completeThrough := d 30,heads := []},
   sanction := {ref := r,currency := "рубль",incident := ⟨r.duty,r.debtor,r.creditor,.contract,
     fun _ => some 4000,fun _ => .liable⟩,throughDay := 24}}
example : atDay work 23 = kept ∧ atDay work 24 = closed .contractEnded := by constructor <;> rfl

end Obligations.PerformanceAfterLiabilityExamples
