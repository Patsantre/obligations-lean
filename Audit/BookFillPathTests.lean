import Audit.BookFillPathScope
namespace Obligations.Audit.BookFill.ChargeTests
open Surety DebtAssumption BookReadings
open BookCashContractTests (j)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def transferPlan : BookCash.Shift String String :=
  ⟨"перевод","новый",⟨false,false,false⟩,.debtors,⟨8,0⟩,some ⟨9,0⟩,none,
   ⟨10,0⟩,⟨10,0⟩,
   [⟨"поставка","до замены",⟨8,1⟩,.external ⟨"Д","Ц",(),100,.principal⟩⟩,
    ⟨"поставка","после замены",⟨9,1⟩,.external ⟨"новый","Ц",(),150,.principal⟩⟩],
   "встречное",120,"документы",.perform "передать документы",⟨9,2⟩,none,[]⟩

def inheritedPlan : BookCash.Estate String String :=
  ⟨"наследство","наследник",some 85,⟨11,0⟩,⟨12,0⟩,⟨13,0⟩,⟨13,0⟩,
   [⟨"часть",⟨12,1⟩,20⟩],[⟨"другой долг",⟨12,2⟩,15⟩]⟩

def initialPath : DebtPath String :=
  ⟨"поставка","Д","Ц",endDate,350,transferPlan,{account := PluralObligation.Account.start _},
    {finding := .noConsent},⟨9,0⟩,inheritedPlan⟩

def transition := ((pathFile initialPath).atTime transferPlan.cut transferPlan.known).toOption.get (by rfl)
def continued : DebtPath String := {initialPath with running := transition.1,decision := transition.2}
def examined : Review String := ⟨"платёж Ф",450,400,[ruling 150]⟩

theorem path_ok : PathOK continued := by
  refine ⟨by decide,rfl,rfl,by decide,by decide,by decide,?_,by rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    by decide,by decide,rfl,rfl,rfl⟩
  intro t h
  cases h
  rfl

theorem attempt_ok : AttemptOK invoice j := ⟨by decide,by decide,by decide,by decide,by rfl⟩

theorem continued_link : pathLink continued limited splitSale provedIV 5 endDate enteredIV examined :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,((reviewed limited splitSale provedIV 5 endDate enteredIV examined).toOption.join.get (by rfl)),by rfl,by rfl,by rfl,by rfl,by rfl,by rfl⟩

def amountsAfter (path : DebtPath String) :=
  ((estateInput path).ledger.balance path.estate.cut path.estate.known (fun _ n => n)).toOption.map
    fun row => (row.afterPayments,row.recoverable)

theorem path_amounts :
    continued.running.account.remaining = 100 ∧
    (estateInput continued).ledger.debt.claim.quantity = 100 ∧
    amountsAfter continued = some (80,some 50) := ⟨rfl,rfl,by rfl⟩

end Obligations.Audit.BookFill.ChargeTests
