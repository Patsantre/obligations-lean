import Audit.BookPointLossFault
import Obligations.SubsidiaryRecourse
import Obligations.IndemnityTransfer
namespace Obligations.Audit.BookPointLoss
open Damages
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {K P A : Type} [DecidableEq K] [DecidableEq P]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Subsidiary

def sale : Sale Nat Nat := ⟨1,2,3,100⟩
def loan := Security.Installments.ofSale sale 47 1 [⟨10,100⟩] [] (by decide)
def key : Subsidiary.Ref Nat Nat := ⟨47,72,1,1,2,3⟩
def supply (paid : Bool) : Subsidiary.Case Nat Nat :=
  {ledger := ⟨key,loan,date 31,if paid then [⟨key,1,3,1,.additional 3,100,date 18,date 18⟩] else []⟩,
   basis := .contract 72,applies := yes,effective := date 1,
   calls := [⟨key,1,1,2,date 11,date 11,0,100,none⟩],
   answers := [⟨key,1,2,1,date 12,date 12,⟨0,100⟩,true⟩],completeThrough := date 31}

def recourse (warn : Bool) :=
  let f : InternalFile Nat Nat :=
    {completeThrough := date 31,calls := [⟨key,3,1,3,date 13,date 13,100,yes⟩],
     objections := [⟨key,8,2,3,date 10,date 20,yes,⟨70,100⟩⟩],
     warnings := if warn then [⟨key,3,3,2,date 14,yes⟩] else []}
  (supply true).internal f (.regress (.contract 91) yes) (date 22) (date 30)

theorem notice :
    recourse false = .ok ⟨.regress,100,100,30,0,70⟩ ∧
    recourse true = .ok ⟨.regress,100,0,0,0,100⟩ := by exact ⟨rfl,rfl⟩

def replaceClaim (n : Nat) :=
  let v : Finding Nat := ⟨9,date 12,date 17,yes,n⟩
  ({supply false with calls := [],answers := [],procedure := .replaces v}).position (date 12) (date 31)

theorem independent (n : Nat) :
    replaceClaim n = .ok ⟨100,min n 100,0,min n 100⟩ := by rfl

def indemnity (k : Indemnity.ContractKind) : Indemnity.Case Nat Nat :=
  {clause := {
    contract := 1,id := 2,debtor := 3,creditor := 4,agreed := date 2,kind := k,
    bothInBusiness := no,individualParty := yes,explicitIndemnity := yes,clauseConcluded := yes,
    clauseValid := yes,risk := 5,target := 6,protectedLosses := [(7,6)],currency := 8,price := some (.fixed 50)}
   event := ⟨⟨1,2,9,3,4,date 5⟩,5,6,.decided true (date 5),yes,yes,no⟩
   market := {place := 10,currency := 8},losses := [],completeThrough := date 40}

theorem individual (k : Indemnity.ContractKind) :
    (indemnity k).covered (date 6) (date 10) = .ok (decide (k ≠ .other)) := by
  cases k <;> rfl

theorem noOrder (c : Indemnity.Case K P) (cut seen : Moment) (absent : c.review = none) :
    c.awarded cut seen = c.contractAmount cut seen := by
  cases h : c.contractAmount cut seen with
  | error e => simp [Indemnity.Case.awarded,h,bind,Except.bind]
  | ok n =>
    by_cases z : n = 0 <;> simp [Indemnity.Case.awarded,h,z,absent,bind,Except.bind,pure,Except.pure]

theorem third (c : Indemnity.Case K P) (t : Indemnity.ThirdPartyClaim K P) (f : File K P)
    (b : Option (Breach K P)) (x : ClaimTransfer.File K P K)
    (xs : List (ClaimTransfer.File K P K)) (cut seen : Moment)
    (same : f.ref.debtor = c.event.ref.debtor ∨ f.ref.debtor = c.event.ref.creditor) :
    c.transfers t f b x xs cut seen = .error .scope := by
  rcases same with h|h <;> simp [Indemnity.Case.transfers,h,bind,Except.bind,throw,MonadExceptOf.throw]

end Obligations.Audit.BookPointLoss
