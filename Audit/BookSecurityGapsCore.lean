import Audit.BookMediumReadings
import Audit.BookPauseRoute
import Audit.BookDoubleTests
import Obligations.SecurityPaymentInterest
import Obligations.SuretySubrogation
namespace Obligations.Audit.BookSecurityGaps
open Surety
variable {K P : Type} [DecidableEq K] [DecidableEq P]

theorem compare (f : DemandFacts) (n : Nat) :
    Route.subsidiary.available f n = Route.solidary.available f n ↔
      n = 0 ∨ ((f.reply = .refused ∨ f.reply = .reasonableTimeExpired) ∧
        f.directlyRecoverable = 0) := by
  cases h : f.reply <;> simp [Route.available,Route.ready,h] <;> omega

theorem special (f : RecoveryFile K P) (day start other due lost : Nat)
    (a b : RecoveryChoice) :
    f.againstDebtor day start a lost (.special due) =
      f.againstDebtor day other b 0 (.special due) := by
  unfold RecoveryFile.againstDebtor
  rfl

theorem noInterest (f : SecurityPayment.File K P) (day : Nat)
    (calendar : Nat → InterestForUse.Day) (rounding : CurrencyClause.Rounding)
    (h : SecurityPayment.History K P)
    (read : f.history (.endOfDay day) = .ok h)
    (absent : f.terms.interest = none) :
    f.interestThrough day calendar rounding =
      .ok ⟨0,(h.atCut (.endOfDay day)).interestPaid⟩ := by
  simp [SecurityPayment.File.interestThrough,read,absent,Except.mapError,bind,Except.bind,pure,Except.pure]

open IndependentGuarantee IndependentGuarantee.GuaranteeResponse

theorem afterHold (r : Examination.Report K P) (s : Suspension K)
    (claim : Obligation P (Transfer K))
    (clear : r.refusalReasons = []) (due : r.outstanding = some claim)
    (started : r.asOf.before s.act.start = false)
    (cap : r.asOf.before s.act.cap = false)
    (held : s.act.start.before s.actualEnd = true)
    (lawful : s.authority s.act.start = .justified) :
    disposition r (some s) = .payAfterHold claim := by
  simp [disposition,clear,due,Id.run,List.isEmpty,started,cap,held,lawful]

theorem special_due (due : Nat) :
    BookSubrogation.mixed.againstDebtor 2 3 (.originalTerms 0) 0 (.special due) =
      .ok (Money.paymentDuty "Д" "П" id due) := by rfl

end Obligations.Audit.BookSecurityGaps
