import Audit.BookDebtFormCore
namespace Obligations.Audit.BookDebtForm
open DebtAssumption BookIncoming
open Surety (Moment)
open ClaimTransfer.Formality (FileFacts Reference Medium Level Instrument)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open ClaimTransfer.Formality (Effect Knowledge)
def thirdResult (f : FileFacts Nat Nat) (k : Knowledge) : Except Problem Effect := do
  if (← viaCession f).finding != .transferred then return .noTransfer
  ((doc f).registrationAt (fun ref => ref.covers 1 proposal) cut k).mapError Problem.form

theorem publicEffect (f : FileFacts Nat Nat) (k : Knowledge) :
    a.registration (caseFile f) 8 cut cut k = thirdResult f k := by
  unfold thirdResult
  rw [← referral]
  rfl

end Obligations.Audit.BookDebtForm
