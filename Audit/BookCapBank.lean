import Audit.BookCapRange
namespace Obligations.Audit.BookCap
open IndependentGuarantee IndependentGuarantee.GuarantorLiability
variable {K P : Type}

open BookBeneficiary (ledger)
def source :=
  let bank := BookBank.file ledger false
  let first := BookBank.raw ledger
  let second := {first with main := {first.main with demand := "другое"}}
  {bank with caseData := {bank.caseData with filings := some [first,second]}}

def result (x : Line) (held : Option Nat) (cap : LiabilityLimit) (c : Conduct) :=
  let evidence : GuarantorLiability.Evidence String String :=
    {guarantee := "г",demand := "т",cash := "RUB",conduct := c,reservedForOthers := held}
  let proc : GuaranteeResponse.Proceedings String String := {guarantee := "г",demand := "т"}
  let state : Variation.State String String := {initial := BookBank.terms ledger}
  let main := some (BookBank.bankRight ledger)
  (settle source proc evidence ⟨18,3⟩ state main x.interest 0 x.delay
    (excessLoss x.interest x.delay) x.other cap).map Award.grossLiability

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem bank_result (x : Line) (held room : Nat) :
    result x (some held) (.additional room) .absenceOfIntentProved =
      .ok (min (gross x) (room-held)) := by
  let due := x.interest + 0 + excessLoss x.interest x.delay + x.other
  have eq : due = gross x := by simp [due,noDoubleRecovery,gross]
  let out := applyLimit due (some (room - (0 + held))) .absenceOfIntentProved
  let award := fun n => Award.mk (some (BookBank.bankRight ledger)) x.interest 0 x.delay x.other n 0
    (Money.paymentDuty "банк" "фонд" (Transfer.mk (.money "RUB")) (n-0))
  have same : result x (some held) (.additional room) .absenceOfIntentProved =
      (out >>= fun a => Except.ok (award a)).map Award.grossLiability := by rfl
  rw [same]
  simp [out,eq,limited,bind,Except.bind,Except.map,award]

def fault : Line := ⟨60,90,10⟩

theorem separate :
    result fault none .ordinary .unresolved = .ok 100 ∧
    result fault none (.additional 50) .absenceOfIntentProved = .error .otherClaims ∧
    result fault (some 10) (.additional 50) .absenceOfIntentProved = .ok 40 ∧
    result fault (some 10) (.includingPrincipal 440) .absenceOfIntentProved = .ok 30 ∧
    result fault (some 10) (.additional 50) .intentional = .ok 100 ∧
    result fault (some 10) (.additional 50) .unresolved = .error .limit := by
  repeat' first | apply And.intro | rfl

end Obligations.Audit.BookCap
