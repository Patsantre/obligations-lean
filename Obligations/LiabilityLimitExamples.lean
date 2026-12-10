import Obligations.WorkPenalty
import Obligations.DamageExamples
import Obligations.DefaultInterestExamples

namespace Obligations.LiabilityLimitExamples
open Damages
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
private def t (day : Nat) : Moment := ⟨day,12⟩
private def fact (b : Bool) : Evidence := .decided b (t 1)
private abbrev F := File String String
private def powerRef : Ref String String :=
  ⟨"энергоснабжение","подача энергии","перерыв","энергоснабжающая организация","мастерская",t 21⟩
-- Вина и причинная связь установлены. Денежные величины условны.
private def energy : F := {
  ref := powerRef, market := {place := "Тула",currency := "рубль"}, completeThrough := t 30
  heads := [⟨"испорченные материалы",t 22,fact true,.actual (.established 1200 (t 23))⟩,
            ⟨"отменённый заказ",t 22,fact true,.estimatedProfit (.judicial (some (t 23,700)))⟩]}
private def law : StatutoryMeasure String := {provision := "п. 1 ст. 547 ГК РФ",actualOnly := true}
private def clause : CapClause String := {
  id := "предел убытков", agreed := t 10, cap := 600, adhesion := fact false,
  consumerCreditor := fact false, intentionalBreach := .decided false (t 23), otherBar := fact false}
private def terms : LimitTerms String String := ⟨powerRef,some law,some clause⟩
private def applied (c : CapClause String) := {energy with limitTerms := some {terms with clause := some c}}
private def adhesion := {clause with adhesion := fact true}
private def status (c : CapClause String) (cut := t 28) :=
  ({terms with clause := some c} : LimitTerms String String).clauseStatus cut (t 30)
private def net (f : F) (cut := t 28) (asOf := t 30) :=
  (f.award (some ⟨f.ref,.liable⟩) cut asOf Prod.mk).map (·.damages)
private def settled (f : F) :=
  {f with receipts := [⟨f.ref,"перевод",f.market.currency,t 26,t 26,.paidDamages,300⟩]}

example :
    net energy = .ok 1900 ∧
    net {energy with limitTerms := some {terms with clause := none}} = .ok 1200 ∧
    net (applied adhesion) = .ok 1200 ∧ status adhesion = .void400 ∧
    net (settled (applied adhesion)) = .ok 900 ∧
    net (applied clause) = .ok 600 ∧ net (settled (applied clause)) = .ok 300 ∧
    status {clause with consumerCreditor := fact true, adhesion := .pending} = .void400 ∧
    status {adhesion with agreed := t 25} (t 24) = .absent ∧
    net (applied {adhesion with agreed := t 25}) (t 24) = .ok 1200 ∧
    net (applied {adhesion with agreed := t 25}) = .ok 600 ∧
    status {adhesion with agreed := t 25,otherBar := fact true} = .otherBar ∧
    net (applied {adhesion with agreed := t 25,otherBar := fact true}) = .ok 1200 ∧
    status {clause with intentionalBreach := .decided true (t 23)} = .void401 ∧
    net (applied {clause with intentionalBreach := .decided true (t 23)}) = .ok 1200 := by
  repeat' first | apply And.intro | rfl

private def uncertain := {clause with consumerCreditor := .pending}
private def unprovedProfit : F := {(applied adhesion) with
  infringerIncome := some ⟨t 22,.pending,.judicial none⟩,
  heads := energy.heads ++ [⟨"другой доход",t 22,.pending,.estimatedProfit (.judicial none)⟩]}
example :
    net (applied uncertain) = .error (.factNeeded clause.id) ∧
    net (applied {uncertain with cap := 1200}) = .ok 1200 ∧
    net (applied {clause with intentionalBreach := .pending}) = .error .intentEvidence ∧
    net unprovedProfit = .ok 1200 ∧
    net {energy with limitTerms := some {terms with statute := none,clause := some adhesion}} = .ok 600 ∧
    net {energy with
      limit := .byLaw 900,limitTerms := some {terms with statute := none,clause := some adhesion}} = .ok 900 ∧
    net {energy with limitTerms := some {terms with ref := {powerRef with episode := "другой перерыв"}}} = .error .scope ∧
    net {(applied uncertain) with limit := .byLaw 500} = .ok 500 ∧
    net {(applied clause) with limit := .inAdvance 750 .pending} = .ok 600 := by
  repeat' first | apply And.intro | rfl

-- Проверка общей модели подряда с условной числовой границей. Число 1000
-- служит входом теста и не приписывается какой-либо норме о подряде.
private def building := DamageExamples.constructionLosses
private def numerical : StatutoryMeasure String := ⟨"условие числового примера",false,some 1000⟩
private def works (c : CapClause String) :=
  settled {building with limitTerms := some ⟨building.ref,some numerical,some c⟩}
private def withFine (f : F) := Damages.PenaltyRecovery.work ContractTransferExamples.construction f
  {currency := f.market.currency,base := .fixed 0,
   clause := some {debtId := f.ref.duty,form := .signedDocument,agreedForThisBreach := true,tariff := {fine := 500}}}
  none ⟨t 30,[]⟩ (t 28) (t 30) (fun _ => .liable) (fun _ => .liable)
example :
    withFine (works adhesion) = .ok (.payable (.ok 500) (.ok 700)) ∧
    withFine (works clause) = .ok (.payable (.ok 500) (.ok 300)) ∧
    withFine (works uncertain) = .ok (.payable (.ok 500) (.error (.factNeeded clause.id))) ∧
    net (works {clause with cap := 1000,otherBar := .pending}) = .ok 700 := by
  repeat' first | apply And.intro | rfl

-- Проценты и убытки по одному денежному обязательству и одной истории платежей.
private def account := DefaultInterestExamples.historicSupply
private def interest (intent : Evidence) :=
  let f := DefaultInterestExamples.supplyLosses
  let c := {clause with cap := 15000,intentionalBreach := intent}
  let file := {f with limitTerms := some ⟨account.ref,none,some c⟩}
  (account.claims file ⟨736179,24⟩ ⟨736182,24⟩).map (fun result => (result.interest,result.damages))
example :
    interest (fact false) = .ok (.ok 30790,.ok 15000) ∧
    interest (fact true) = .ok (.ok 30790,.ok 19210) ∧
    interest .pending = .ok (.ok 30790,.error (.damages .intentEvidence)) := by
  repeat' first | apply And.intro | rfl

end Obligations.LiabilityLimitExamples
