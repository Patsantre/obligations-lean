import Audit.BookIntakeChange
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


open BookExit hiding t
variable (f : Finale Party) (r : Profile)
local notation "A" => f.account
local notation "V" => f.provider
local notation "E" => f.vote
local notation "T" => BookExit.t f.account
set_option maxHeartbeats 600000

def accordTest :=
  let n := BookExit.after A f.part
  let k := BookExit.reading r
  let free := match k with | .sarbash => f.account.due | .deferred => n
  decide ((observe A k f.part .beforeReceipt).toOption =
    some (f.account.due,⟨f.account.due,⟨free,free⟩⟩) ∧
    (observe A k f.part .receipt).toOption = some (n,⟨n,⟨n,n⟩⟩))

theorem accord_exact : accordTest f r = true ↔ BookExit.check A (BookExit.reading r) f.part := by
  simp only [accordTest,BookExit.check,decide_eq_true_iff,ok_option]
  cases BookExit.reading r <;> rfl

def releaseTest :=
  let k := finalRelease A f.objected f.intact
  decide ((atNotice A f.objected f.intact (base A) (T 2)).toOption =
    some (if f.intact then (.presumed,some (T 2),f.account.rest) else (.ineffective,none,f.account.due)) ∧
    (atNotice A f.objected f.intact (base A) (T 6)).toOption = some k ∧
    (replay A f.objected f.intact).toOption = some k)

theorem release_exact : releaseTest f = true ↔ releaseCheck A f.objected f.intact := by
  simp only [releaseTest,releaseCheck,decide_eq_true_iff,ok_option]

def anySuccess {Err X : Type} (x : Except Err X) := x.toOption.isSome

theorem any_exact {Err X : Type} (x : Except Err X) :
    anySuccess x = true ↔ ∃ z, x = .ok z := by
  cases x <;> simp [anySuccess,Except.toOption]

end Obligations.Audit.BookFill.Intake
