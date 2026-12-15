import Audit.BookChronologyVerdict
namespace Obligations.Audit.BookChronology.Tests
open Surety Security Consistency Composition SuretyConsistency BookReadings

def file : RecoveryFile Nat String where
  loan := ⟨51,"заёмщик","банк",1,100,[⟨5,100⟩],by decide,[]⟩
  terms := {
    id := 71, debtor := "заёмщик", creditor := "банк", surety := "поручитель"
    scope := .specified 51, formation := .writtenAgreement, effectiveFrom := 0}

def p : ConsecutivePayments Nat String :=
  ⟨file,⟨8,60⟩,⟨9,20⟩,by decide,{},.unsecuredFirst⟩

def out := finish p ⟨20,0,0⟩
def cut : Moment := ⟨12,1⟩
def suit (t : Moment) (n : Nat) : Filing Nat String :=
  ⟨51,71,"банк","поручитель",t,.court,n⟩

def claims (xs : List (Filing Nat String)) :=
  creditorClaims out.file 13 (.debtorLiquidated cut) xs p.demand none p.imputation

theorem raw : p.post = .ok out ∧ due p p.opening = .ok 100 ∧ due p (first p) = .ok 40 ∧
    out.file.collectiblePrincipal 13 p.demand none p.imputation = .ok 20 := ⟨rfl,rfl,rfl,rfl⟩

example : claims [] = .ok ⟨none,none⟩ ∧
    claims [suit ⟨10,0⟩ 5] = .ok (result out.file 5) ∧
    claims [suit ⟨7,0⟩ 90] = .error .filingScopeUnresolved ∧
    claims [suit cut 5] = .error .simultaneousEvents ∧
    claims [suit ⟨12,2⟩ 5] = .ok ⟨none,none⟩ := ⟨rfl,rfl,rfl,rfl,rfl⟩

def account := stages p out 100 40 cut 13 20

theorem exact_results (xs : List (Filing Nat String)) (t : State)
    (seen : scan out.file cut 13 xs ⟨0,0,0⟩ = .ok t) :
    works (refs (account t)) (plan (account t)) (fun b => b = input (account t)) sarbash ∧
    (∀ o, possible (account t) sarbash o ↔
      ∃ n, (lo 20 t ≤ n ∧ n ≤ hi 20 t) ∧ o = sheet ⟨20,0,0⟩ n) ∧
    ((∃ err, claims xs = .error err) ↔ filingModel.gap (account t).filing ()) := by
  obtain ⟨run,before,after,balance⟩ := raw
  obtain ⟨u,h,_,w,rangeAll,_,gap⟩ := joint p out 100 40 cut 13 xs 20 run before after
    (by decide) (by decide) (by decide) balance
  cases Except.ok.inj (h.symm.trans seen)
  exact ⟨w sarbash,rangeAll sarbash,gap⟩

example (o : Sheet) : possible (account ⟨0,10,90⟩) sarbash o ↔
    ∃ n, (10 ≤ n ∧ n ≤ 20) ∧ o = sheet ⟨20,0,0⟩ n :=
  (exact_results [suit ⟨7,0⟩ 90] ⟨0,10,90⟩ rfl).2.1 o

example : possible (account ⟨0,5,5⟩) sarbash (sheet ⟨20,0,0⟩ 5) :=
  ((exact_results [suit ⟨10,0⟩ 5] ⟨0,5,5⟩ rfl).2.1 _).mpr ⟨5,⟨by decide,by decide⟩,rfl⟩

end Obligations.Audit.BookChronology.Tests
