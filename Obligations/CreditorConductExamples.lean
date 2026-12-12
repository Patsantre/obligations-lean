import Obligations.CoverDamages
import Obligations.Responsibility
import Obligations.WorkPenalty
import Obligations.DamageExamples
import Obligations.DefaultInterestExamples

namespace Obligations.CreditorConductExamples
open Damages Damages.CreditorConduct
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)
private def t (day : Nat) : Moment := ⟨day,12⟩
private def yes (day := 24) : Evidence := .decided true (t day)
private def no : Evidence := .decided false (t 24)
private def shared := Reason.sharedBreach yes yes yes
private def omitted := Reason.couldMitigate yes yes yes
private def r : Ref String String := ⟨"охрана склада","охрана","хищение","охранное предприятие","владелец склада",t 21⟩
private def decision (ref : Ref String String) (target : Target String) (why : Reason) (base left : Nat)
    (throughDay := 24) : Review String String := {
  ref,id := "оценка суда",currency := "рубль",target,throughTime := t throughDay,
  evidenceClosed := some (t 27),reasons := [why],order := some ⟨base,left,t 28⟩}
private def guardLoss : File String String := {
  ref := r,market := {place := "Тула",currency := "рубль"},completeThrough := t 31,
  heads := [⟨"товар",t 21,yes,.actual (.established 100000 (t 24))⟩],
  receipts := [⟨r,"частичная выплата","рубль",t 29,t 29,.paidDamages,10000⟩]}
private def guard (strict : Bool) : Responsibility.Case String String := ⟨r,fun _ =>
  {wrongful := yes,inBusiness := .decided strict (t 24)},some (t 27)⟩
private def split := decision r .allDamages shared 100000 70000
private def money (f : File String String) (strict := true) (cut := t 30) (asOf := t 30) :=
  ((guard strict).award f (some r) cut asOf Prod.mk).map (fun a => (a.furtherReduction404,a.damages))
private def guarded (xs : List (Review String String)) := {guardLoss with creditorConduct := xs}
example :
    money (guarded [split]) = .ok (30000,60000) ∧ money (guarded [split]) false = .ok (30000,60000) ∧
    money (guarded [split,split]) = .ok (30000,60000) ∧
    money (guarded [split]) true (t 27) (t 27) = .error (.factNeeded split.id) ∧
    money (guarded [{split with order := some ⟨100000,100000,t 28⟩}]) = .error (.conflictingEntry split.id) ∧
    money (guarded [{split with reasons := [omitted],order := some ⟨100000,100000,t 28⟩}]) = .ok (0,90000) ∧
    money (guarded [{split with reasons := [.sharedBreach .pending yes yes],order := none}]) = .ok (0,90000) ∧
    money (guarded [{split with reasons := [.sharedBreach yes yes no],order := none}]) = .ok (0,90000) ∧
    money (guarded [split,{split with currency := "евро"}]) = .error (.conflictingEntry split.id) ∧
    money (guarded [{split with currency := "евро"}]) = .error .scope := by
  repeat' first | apply And.intro | rfl

private def sale : Ref String String := ⟨"продажа","партия","отказ","продавец","покупатель",t 20⟩
private def replacement : Cover.Deal String String := ⟨sale,"замена",sale.creditor,"другой продавец",
  t 26,t 26,yes 26,yes 26,"товар","рубль",10,15000⟩
private def offer : Cover.EarlierOffer String String := {
  ref := sale,item := "товар",currency := "рубль",creditorLearned := t 20,opens := t 21,expires := t 24,
  reasonableThrough := t 23,termsKnown := t 22,units := 10,unitPrice := 12500,extraCost := 0,
  reasonableAndFeasible := yes 22,omitted := yes 26}
private def coverFile : File String String := {
  ref := sale,market := {place := "Тула",currency := "рубль"},completeThrough := t 31,
  heads := [⟨"отдельные расходы",t 22,yes,.actual (.established 900 (t 24))⟩],
  receipts := [⟨sale,"возмещение","рубль",t 29,t 29,.paidDamages,5000⟩]}
private def shop (o := offer) (accept := true) (prior := 0) := do
  let (why,saved) ← o.comparison replacement (t 26) (t 26)
  let review := decision sale (.head "разница") why 50000 (if accept then 50000-saved else 50000) 26
  let prices : Cover.Prices String String := {
    completeThrough := t 30,deals := [replacement],
    avoidable := if prior == 0 then none else some (sale,.deals false,t 28,prior)}
  let granted ← Cover.award {coverFile with creditorConduct := [review]} ⟨sale,.liable⟩ "разница"
    ⟨sale,t 21,t 21,yes 21⟩ ⟨"товар","Тула","рубль",10,10000,.buy⟩ prices (.deals false) (t 30) (t 30) Prod.mk
  return (saved,granted.damages)
example :
    shop = .ok (25000,20900) ∧ shop offer true 25000 = .ok (25000,20900) ∧
    shop offer false = .ok (25000,45900) ∧
    shop {offer with units := 6,extraCost := 1000} = .ok (14000,31900) ∧
    shop {offer with creditorLearned := t 25} = .ok (0,45900) ∧
    shop {offer with currency := "другая валюта"} = .error .scope ∧
    shop offer true 30000 = .error (.conflictingEntry "оценка суда") := by
  repeat' first | apply And.intro | rfl

-- Намокание товара после ошибочной выгрузки и отдельная стоимость перевозки.
private def spoiled : File String String := {coverFile with receipts := [],heads := [
  ⟨"порча",t 23,yes,.actual (.established 4000 (t 24))⟩,
  ⟨"доставка на свой склад",t 23,yes,.actual (.established 1000 (t 24))⟩]}
private def spoilage := decision sale (.head "порча") omitted 4000 1500
private def losses (f : File String String) :=
  (f.award (some ⟨f.ref,.liable⟩) (t 30) (t 30) Prod.mk).map (·.damages)
example :
    losses {spoiled with creditorConduct := [spoilage]} = .ok 2500 ∧
    losses {spoiled with creditorConduct := [spoilage,decision sale .allDamages omitted 5000 2500]} = .ok 2500 ∧
    losses {spoiled with creditorConduct := [{spoilage with target := .head "чужой товар"}]} = .error .scope ∧
    losses {spoiled with creditorConduct := [spoilage],receipts := [⟨sale,"ремонт","рубль",t 29,t 29,.restored "порча",1000⟩]} =
      .error (.conflictingEntry spoilage.id) := by repeat' first | apply And.intro | rfl

private def works := DamageExamples.constructionLosses
private def fine : PenaltyRecovery.WorkSanction String := {
  currency := works.market.currency,base := .fixed 0,lastDay := some 22,
  clause := some {debtId := works.ref.duty,form := .signedDocument,agreedForThisBreach := true,tariff := {fine := 800}}}
private def fine404 := decision works.ref .penalty (.increasedPenalty yes yes) 800 600 22
private def reduce333 : Penalty.Findings := {
  debtor := .business,motion := .reasonedFirstInstance,clearlyDisproportionate := true,
  exceptionalCase := true,unjustifiedBenefitProved := true}
private def work (reviews : List (Review String String)) (sanction := fine) :=
  PenaltyRecovery.work ContractTransferExamples.construction {works with creditorConduct := reviews} sanction none
    ⟨t 30,[]⟩ (t 28) (t 30) (fun _ => .liable) (fun _ => .liable)
example :
    work [fine404] = .ok (.payable (.ok 600) (.ok 1300)) ∧
    work [fine404] {fine with review := some ⟨22,t 28,reduce333,some ⟨true,600⟩,some 500,0,.bookGap⟩} =
      .ok (.payable (.ok 500) (.ok 1400)) ∧
    work [fine404,decision works.ref .allDamages omitted 1900 1300] = .ok (.payable (.ok 600) (.ok 700)) ∧
    work [{fine404 with reasons := [omitted],order := none}] = .ok (.payable (.ok 800) (.ok 1100)) := by
  repeat' first | apply And.intro | rfl

private def supply := DefaultInterestExamples.supplyLosses
private def interestReview : Review String String := {
  ref := supply.ref,id := "вклад кредитора",currency := supply.market.currency,target := .allDamages,
  throughTime := ⟨736179,24⟩,evidenceClosed := none,reasons := [omitted],
  order := some ⟨50000,35000,⟨736181,24⟩⟩}
example :
    (DefaultInterestExamples.historicSupply.claims {supply with creditorConduct := [interestReview]}
      ⟨736179,24⟩ ⟨736182,24⟩).map (fun a => (a.interest,a.damages)) = .ok (.ok 30790,.ok 4210) := by rfl

end Obligations.CreditorConductExamples
