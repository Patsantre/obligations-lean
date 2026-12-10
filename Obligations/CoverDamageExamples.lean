import Obligations.CoverDamages
import Obligations.ContractTransferExamples

namespace Obligations.CoverDamageExamples
open Damages Damages.Cover
open Surety (Moment)
private def t (day : Nat) (hour := 12) : Moment := ⟨day,hour⟩
private def yes (day : Nat) := ClaimTransfer.Statutory.Evidence.decided true (t day)
private def build := ContractTransferExamples.construction
private def customer := build.source.counterparty
private def contractor := build.agreement.ref.incoming
private def r : Ref String String := ⟨build.source.contract,"работы","просрочка",contractor,customer,t 21 0⟩
def endWork : Ending String String := ⟨r,t 24,t 24,yes 24⟩
private def f : File String String := {
  ref := r,market := {place := "Тула",currency := "рубль"},completeThrough := t 30,
  heads := [⟨"санкция покупателю",t 22,yes 23,.actual (.established 900 (t 23))⟩]}
private def deal (id : String) (day qty n : Nat) : Deal String String :=
  ⟨r,id,customer,"бригада "++id,t day,t day,yes day,yes day,"секция","рубль",qty,n⟩
private def early := deal "А" 23 2 1300
private def late := deal "Б" 26 2 1200
private def quote (place : String) (stamp : Moment) (price : Nat) : Spot String :=
  ⟨"секция",place,"рубль",stamp,stamp,price⟩
private def prices : Prices String String := {
  completeThrough := t 30,deals := [early,late],
  spots := [quote "Тула" (t 24) 1400,quote "Тула" (t 24 16) 1700,quote "Тула" (t 25) 3000,quote "Орёл" (t 24) 1250]}
private def scenario (p : Prices String String) (method : Method) (day : Nat)
    (ending := endWork) (c := build) (source := f) (terms : WorkPrice String := ⟨r.contract,r.duty,"цена",10,1000,0⟩) :=
  (workClaim c source ending terms "разница" id p method (t day) (t 30) (fun _ => .liable) Prod.mk).map
    (fun (original,answer) => (original,answer.damages))

example :
    scenario prices (.deals false) 22 = .ok (4,900) ∧
    scenario prices (.deals false) 23 = .ok (4,900) ∧
    scenario prices (.deals false) 24 = .ok (0,1500) ∧
    scenario prices (.deals true) 24 = .ok (0,2300) ∧
    scenario prices (.deals false) 26 = .ok (0,1900) ∧
    scenario prices .current 26 = .error (.damages .replacementExists) ∧
    scenario {prices with deals := [late,early,late]} (.deals false) 26 = .ok (0,1900) ∧
    scenario {prices with deals := [early,{late with unitPrice := 700}]} (.deals false) 26 = .ok (0,900) ∧
    scenario prices (.deals false) 26 {endWork with causedByBreach := .decided false (t 25)} = .ok (0,900) ∧
    scenario prices (.deals false) 26 {endWork with causedByBreach := .pending} =
      .error (.damages (.factNeeded r.episode)) := by repeat' first | apply And.intro | rfl

private def marketOnly := {prices with deals := []}
private def remote := {marketOnly with
  spots := [quote "Орёл" (t 24) 1250]
  fallback := some ⟨"Орёл",yes 24,yes 24,50⟩}
private def b : Breach String String := ⟨r,.liable⟩
private def sellerLot : Lot String := ⟨"секция","Тула","рубль",4,1500,.sell⟩
private def abstractSeller (p : Prices String String) :=
  (difference b endWork sellerLot p .current (t 26) (t 30)).map Result.difference

example :
    scenario remote .current 26 = .ok (0,2100) ∧
    scenario {remote with fallback := some ⟨"Орёл",.pending,yes 24,50⟩} .current 26 =
      .error (.damages (.marketEvidence "секция")) ∧
    scenario {remote with spots := (quote "Тула" (t 24) 1400) :: remote.spots} .current 26 = .ok (0,2500) ∧
    abstractSeller marketOnly = .ok 400 ∧ abstractSeller remote = .ok 1200 ∧
    scenario {prices with deals := [early,{late with units := 3}]} (.deals false) 26 = .error (.damages .scope) ∧
    scenario {prices with deals := [{early with supplier := contractor}]} (.deals false) 26 = .error (.damages .scope) ∧
    scenario {prices with deals := [{early with comparable := .decided false (t 23)},late]} (.deals false) 26 = .ok (0,1300) ∧
    scenario {prices with avoidable := some (r,.deals false,t 27,300)} (.deals false) 28 = .ok (0,1600) := by
  repeat' first | apply And.intro | rfl

private def finish (n day : Nat) :=
  let receipt := ClaimTransfer.Entry.mk "работы" "последний акт" (t day)
    (DebtAssumption.Posting.external (Key := String) ⟨contractor,customer,"секция",n,.principal⟩)
  {build with performance := build.performance ++ [receipt]}
private def afterAdvance :=
  let credits := build.source.credits.map (fun x => {x with origin := {x.origin with claim := {x.origin.claim with quantity := 8000}}})
  {build with source := {build.source with credits}}
example :
    scenario marketOnly .current 27 endWork (finish 1 23) = .ok (0,2100) ∧
    scenario marketOnly .current 27 endWork (finish 4 20) = .ok (0,0) ∧
    scenario marketOnly .current 27 endWork (finish 1 25) = .error .history ∧
    scenario marketOnly .current 27 endWork (finish 1 24) = .error .history ∧
    scenario marketOnly .current 27 endWork afterAdvance = .error .identity ∧
    scenario marketOnly .current 27 endWork afterAdvance f ⟨r.contract,r.duty,"цена",10,1000,2000⟩ = .ok (0,2500) := by
  repeat' first | apply And.intro | rfl

end Obligations.CoverDamageExamples
