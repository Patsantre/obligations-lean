import Audit.BookPromiseResolve
namespace Obligations.Audit.BookPromise
open IndependentGuarantee
variable {K P : Type}

theorem distinct_inputs :
    infer missing 14 (.subtract source source) "поставка" = some 0 ∧
    infer missing 14 (.subtract source (.observed "другой")) "поставка" = none ∧
    infer missing 14 (.atMost 0 source) "поставка" = some 0 ∧
    infer missing 14 (.fromDay 15 (.fixed 8) (.observed "другой")) "поставка" = some 8 := by decide

def otherPaper := {BookBank.document (BookCashBankTests.L BookCashBankTests.over) with
  issuerKind := .other, guarantor := some "поручитель", writing := ⟨.paper,true,some "поручитель"⟩}

def oral : Surety.Terms String String :=
  {id := "г",debtor := "наследник",creditor := "фонд",surety := "поручитель",
   formation := .oralAgreement,scope := .specified "поставка",effectiveFrom := 11}

def underlying : Surety.Debt String String := ⟨"поставка","наследник","фонд",290,{},{}⟩

theorem separate_review :
    otherPaper.review = .ok (.suretyRules otherPaper) ∧
    suretyAmount (.suretyRules otherPaper) oral underlying 14 [] "RUB" =
      .error (.suretyTerms .invalidWriting) ∧
    suretyAmount (.suretyRules otherPaper) {oral with formation := .writtenAgreement}
      underlying 14 [] "RUB" = .ok 290 := by exact ⟨rfl,rfl,rfl⟩
end Obligations.Audit.BookPromise
