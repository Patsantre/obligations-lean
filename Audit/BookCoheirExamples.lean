import Audit.BookCoheirJournal
namespace Obligations.Audit.BookCoheir
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookApportion BookCoincide
open StatutoryDebt (Holder HeirFact)
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)


def time (day : Nat) : Moment := ⟨day,0⟩
def yes (day : Nat) := Evidence.decided true (time day)
def no := Evidence.decided false (time 1)
def loan : Death.Key String := ⟨"заём","возврат","заёмщик","кредитор"⟩
def book : Discharge.Book String String :=
  let ref := Damages.Ref.mk loan.contract loan.duty "просрочка" loan.debtor loan.creditor (time 5)
  {duties := [⟨{schedule := ⟨ref,time 1,100,[⟨time 5,100⟩],[],time 40⟩},true⟩]}
def payment (payer : String) (n day : Nat) : Row :=
  ⟨loan.duty,payer,time day,.external ⟨payer,loan.creditor,"RUB",n,.principal⟩⟩
def sample (a b : Nat) (extra : List (HeirFact String) := [])
    (rs : List Row := []) (cost : Nat := 0) : File :=
  ⟨⟨"смерть",loan.debtor,time 12,yes 12⟩,⟨loan,.debtor,no,no⟩,book,
    {identified := yes 15, heirs := ⟨loan.creditor,yes 15,some a⟩ :: ⟨"B",yes 15,some b⟩ :: extra,
     journal := rs, otherEstatePayments := if cost = 0 then [] else [⟨"смерть","other",time 16,("B",cost)⟩]},
    time 20,time 20⟩
def original (f : File) := f.event.debtorBalance f.bond f.book f.estate "RUB" f.cut f.known (fun _ n => n)
theorem original_scope : original (sample 20 30) = .error (.debt .scope) ∧
    original (sample 150 150) = .error (.debt .scope) := ⟨rfl,rfl⟩

theorem rejected :
    (sample 20 30 [⟨"C",yes 15,none⟩]).scan "RUB" = .error .valuation ∧
    (sample 20 30 [⟨"C",.pending,some 5⟩]).scan "RUB" = .error .evidence ∧
    (sample 20 30 [⟨"B",yes 15,some 50⟩]).scan "RUB" = .error .duplicate ∧
    (sample 20 30 [] [payment loan.creditor 10 18]).scan "RUB" = .error .journal ∧
    (sample 20 30 [] [payment "B" 10 12]).scan "RUB" = .error .journal ∧
    (sample 20 30 [] [payment "B" 11 18] 20).scan "RUB" = .error .overdrawn :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookCoheir
