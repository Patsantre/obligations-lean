import Audit.BookPackageCutsComplete
import Audit.BookRemedyTests
import Audit.BookPointLossPrice
namespace Obligations.Audit.BookLossCuts
open Damages Damages.Cover
open CoverDamageExamples (endWork)
open Surety (Moment)
open Penalty (DamagesRule)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option quotPrecheck false

def day (d : Nat) : Moment := ⟨d,12⟩
def proved (d : Nat) := ClaimTransfer.Statutory.Evidence.decided true (day d)
def work := BookPackage.exampleCase [] none
def market : Market String :=
  {place := "Тула",currency := "рубль",special := some (.agreement,"Тула",24)}
def actual : Head String := ⟨"штраф третьему лицу",day 22,proved 23,.actual (.established 900 (day 23))⟩
def profit : Head String := ⟨"доход",day 22,proved 23,.profit (proved 23) ⟨500,200,0,0⟩⟩
def fine (rule : DamagesRule) : PenaltyAward String String :=
  ⟨endWork.ref,"рубль",rule,⟨2000,2000,2000⟩,day 22,day 23⟩
def ledger (rule : DamagesRule) : File String String :=
  {ref := endWork.ref,market,completeThrough := day 30,heads := [actual,profit],penalty := some (fine rule)}
def terms : WorkPrice String := ⟨endWork.ref.contract,endWork.ref.duty,"цена",10,1000,0⟩
def replacement : Deal String String :=
  ⟨endWork.ref,"А",endWork.ref.creditor,"бригада",day 23,day 23,proved 23,proved 23,"секция","рубль",2,1300⟩
def quotes (s : Nat) : Prices String String :=
  {completeThrough := day 30,deals := [replacement],
   spots := [⟨"секция","Тула","рубль",day 24,day 24,s⟩]}

def report (rule : DamagesRule) (s cut : Nat) (method : Method := .deals true) :=
  (workClaim work (ledger rule) endWork terms "разница" id (quotes s) method
    (day cut) (day 30) (fun _ => .liable) Prod.mk).map fun v =>
      (v.1,v.2.actual,v.2.profit,v.2.penalty,v.2.damages)

theorem workAt :
    report .offset 1400 20 = .ok (4,0,0,0,0) ∧
    report .offset 1400 23 = .ok (4,900,300,2000,0) ∧
    report .offset 1400 24 = .ok (0,2300,300,2000,600) ∧
    report .offset 1400 26 (.deals false) = .ok (0,1500,300,2000,0) ∧
    report .offset 1400 26 .current = .error (.damages .replacementExists) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rfl

def outstanding (rule : DamagesRule) := (report rule 1400 26).map fun v => (v.2.2.2.1,v.2.2.2.2)
theorem splitAward (rule : DamagesRule) :
    outstanding rule = .ok (BookRemedy.result ⟨rule,2000,2600⟩ 0 0) := by
  cases rule <;> rfl

end Obligations.Audit.BookLossCuts
