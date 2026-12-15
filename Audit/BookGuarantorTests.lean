import Audit.BookGuarantorTable
namespace Obligations.Audit.BookGuarantor
open Surety
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def general : Terms Nat Nat where
  id := 100
  debtor := 0
  creditor := 1
  surety := 2
  formation := .writtenAgreement
  effectiveFrom := 1
  scope := .allExistingAndFuture
  business := true
  totalPaymentLimit := some 90

def oldDebt : Debt Nat Nat := ⟨7,0,1,70,{},{}⟩
def newDebt : Debt Nat Nat := ⟨8,0,1,80,{},{}⟩

theorem once :
    general.amount 5 [oldDebt,newDebt] [] = .ok 90 ∧
    general.amount 5 [oldDebt] [] = .ok 70 ∧
    general.amount 5 [newDebt] [] = .ok 80 ∧
    general.amount 5 [newDebt] [⟨7,4,.principal,30,some 100⟩] = .ok 60 ∧
    general.amount 5 [newDebt] [⟨7,6,.principal,30,some 100⟩] = .ok 80 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem writings :
    {general with formation := .oralAgreement}.check = .error .invalidWriting ∧
    {general with business := false}.check = .error .unsupportedBlanket ∧
    {general with totalPaymentLimit := none}.check = .error .unsupportedBlanket ∧
    {general with formation := .byLaw false}.check = .error .statutoryFactsMissing ∧
    {general with formation := .writtenOfferAccepted}.check = .ok () := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem future :
    atDate general .future 3 8 ⟨7,0,1,3,7,70⟩ = 0 ∧
    atDate general .future 3 8 ⟨8,0,1,4,7,80⟩ = 80 ∧
    atDate general .future 3 6 ⟨8,0,1,4,7,80⟩ = 0 := by decide

def work : Debt Nat Nat := ⟨7,0,1,0,{compensation := ⟨0,55⟩},{}⟩

theorem damages :
    general.amount 5 [work] [] = .ok 55 ∧
    general.amount 5 [{work with charges := {damagesEstablished := false}}] [] =
      .error .valuationRequired ∧
    {general with covers := fun c => c == Component.principal}.amount 5 [work] [] = .ok 0 := by
  exact ⟨rfl,rfl,rfl⟩

def shared100 : Shared 2 100 :=
  let a := JointAccount.start (JointCoverage.whole (n := 2) (face := 100))
  ((a.post (.debtor 0) 20).post (.surety 0) 60).post (.surety 1) 20

theorem equal_shares (x y : Nat) :
    lePair shared100 x y 40 ↔ x ≤ 20 ∧ y = 0 := by
  rw [both]
  change 0 = 0 ∧ 40 ≤ 60 + 20 ∧ x ≤ 60 - 40 ∧ y ≤ 40 - 60 ↔ _
  omega

end Obligations.Audit.BookGuarantor
