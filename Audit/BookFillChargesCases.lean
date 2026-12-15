import Audit.BookFillJournal
namespace Obligations.Audit.BookFill.ChargeTests
open Surety BookReadings BookSanctionTests BookChronology
open BookPaymentLiabilityTests (c)

def loan : RecoveryFile String String where
  loan := ⟨"поставка","Д","К",0,2100,[⟨1,2100⟩],by decide,[]⟩
  terms := {id := "поручительство",debtor := "Д",creditor := "К",surety := "П", scope := .specified "поставка",formation := .writtenAgreement,effectiveFrom := 0}

def pay : ConsecutivePayments String String :=
  ⟨loan,⟨1,100⟩,⟨2,1000⟩,by decide,{},.unsecuredFirst⟩
def out := finish pay ⟨1000,0,0⟩
def cut : Moment := ⟨6,0⟩
def suit : Filing String String :=
  ⟨"поставка","поручительство","К","П",⟨3,0⟩,.court,700⟩

theorem raw : pay.post = .ok out ∧ due pay loan = .ok 2100 ∧ due pay (first pay) = .ok 2000 ∧
    out.file.collectiblePrincipal 7 pay.demand none pay.imputation = .ok 1000 ∧
    sameClaim pay (ctx policy) out ∧ principal pay = 2000 ∧
    nextBase pay (ctx policy) = some 1000 :=
  ⟨by rfl,by rfl,by rfl,by rfl,⟨rfl,rfl,rfl,by decide,by rfl⟩,by rfl,by rfl⟩

def limited := {pay with opening := {loan with terms := {loan.terms with totalPaymentLimit := some 1500}}}
def cappedOut := finish limited ⟨1000,0,0⟩

theorem limited_run : limited.post = .ok cappedOut ∧ due limited limited.opening = .ok 1500 ∧
    due limited (first limited) = .ok 1500 ∧
    cappedOut.file.collectiblePrincipal 7 limited.demand none limited.imputation = .ok 500 ∧
    sameClaim limited (ctx policy) cappedOut ∧ principal limited = 2000 ∧
    nextBase limited (ctx policy) = some 1000 :=
  ⟨by rfl,by rfl,by rfl,by rfl,⟨rfl,rfl,rfl,by decide,by rfl⟩,by rfl,by rfl⟩

end Obligations.Audit.BookFill.ChargeTests
