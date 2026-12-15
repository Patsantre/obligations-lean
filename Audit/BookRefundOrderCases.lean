import Audit.BookRefundOrderSearch
namespace Obligations.Audit.BookRefundOrder
open BookRefund PaymentAllocation
open PaymentDischargeConsistency (room)
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open BookUndue
def general : BookPriority.Level → BookPriority.Status
  | .obligations => .applicable
  | _ => .absent

def facts (i : Nat) : BookImpute.Pair :=
  let tie := BookImpute.binary 5 5 false false
  match i with
  | 0 => tie
  | 1 => BookImpute.binary 4 5 false false
  | 2 => BookImpute.binary 4 5 true false
  | 3 => {tie with notice := .sent .oral .first (some true) .prompt}
  | 4 => {tie with notice := .sent .written .second (some true) .during}
  | 5 => {tie with notice := .sent .written .second (some true) .late}
  | 6 => {tie with notice := .sent .oral .first none .during}
  | _ => tie

def step (n i : Nat) : Step :=
  ⟨bank n 0,if i = 7 then fun _ => .applicable else general,facts i⟩

def answers (a b n i : Nat) :=
  selected (stamp 13) (stamp 13) (catalog a b) [step n i] (exampleFile "часть" a) (exampleFile "второй" b)

def checkTwo (a b : Nat) :=
  verifyPair (stamp 13) (stamp 13) (catalog 6 6) [step 4 0] (first a) (second b)

theorem tie_cases :
    checkTwo 1 3 = false ∧ checkTwo 3 1 = false ∧ checkTwo 2 2 = true ∧
    compute [step 3 0] ⟨6,6⟩ = .error ("возврат",.amount .fractionalUnit) ∧
    compute [step 4 6] ⟨6,6⟩ = .error ("возврат",.choice .receipt) ∧
    compute [step 4 7] ⟨6,6⟩ = .error ("возврат",.scope (.chosen .enrichment)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def nextStep : Step :=
  {step 5 0 with wire := {bank 5 0 with id := "ещё", time := ⟨12,4⟩}}

def subsequent (id : String) (n : Nat) : Row :=
  ⟨id,"ещё",⟨12,4⟩,⟨"Ц","наследник",n⟩⟩

def twoRows (id : String) (a b : Nat) : Case :=
  ⟨tx id,proof 6,journal id a ++ [subsequent id b],6-a-b⟩

theorem history :
    compute [step 2 3,nextStep] ⟨6,6⟩ = .ok ⟨2,3⟩ ∧
    verifyPair (stamp 13) (stamp 13) (catalog 6 6) [step 2 3,nextStep]
      (twoRows "часть" 2 2) (twoRows "второй" 0 3) = true ∧
    verifyPair (stamp 13) (stamp 13) (catalog 6 6) [nextStep,step 2 3]
      (twoRows "часть" 2 2) (twoRows "второй" 0 3) = false ∧
    compute [step 9 3] ⟨6,6⟩ = .ok ⟨0,6⟩ := ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookRefundOrder
