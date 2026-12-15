import Audit.BookIntakeWork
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

def obligationData {X : Type} (o : Obligation Party X) := (o.debtor,o.creditor,o.content)

theorem data_eq {X : Type} (x : Option (Obligation Party X)) (o : Obligation Party X) :
    x.map obligationData = some (obligationData o) ↔ x = some o := by
  cases o
  cases x with
  | none => simp
  | some v => cases v; simp [obligationData]

def changeTest :=
  accepts ((deed A V E).apply (base A) (T 4) (T 6)) fun z =>
  decide (z.status = .replaced ∧ z.ended = [(f.account.key,f.account.due)] ∧
    (z.book.remaining f.account.key (T 4) (T 6)).toOption = some 0) &&
  accepts z.replacementClaim fun x =>
  decide (x.map obligationData = some (obligationData ⟨f.account.key.debtor,f.account.key.creditor,
    .perform (.ownership (fresh A).duty,1)⟩))

theorem change_exact : changeTest f = true ↔ ∃ z, changed A V E z := by
  simp only [changeTest,changed,accepts_iff,decide_eq_true_iff,Bool.and_eq_true,ok_option,data_eq,
    exists_eq_right,and_assoc]

def holdTest :=
  accepts ((secured A V f.rival).atTime (T 3)) fun o =>
  decide (o.owner = V ∧ o.principalBalance = f.account.due ∧ o.coveredDue = f.account.rest)

theorem hold_exact : holdTest f = true ↔ holding A V f.rival 3 V := by
  simp only [holdTest,holding,accepts_iff,decide_eq_true_iff]

end Obligations.Audit.BookFill.Intake
