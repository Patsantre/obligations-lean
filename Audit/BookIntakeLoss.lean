import Audit.BookIntakeLimits
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace Desk
open PaymentAllocation DesignatedPayment BookRevaluation BookPayments
variable {Bank : Type} [DecidableEq Bank] (d : Till Party Bank)
local notation "G" => d.file
local notation "C" => d.cash
local notation "W" => d.file.wires
local notation "H" => d.file.horizon
local notation "R" => d.file.profile
local notation "X" => d.file.first
local notation "Q" => BookRevaluation.docket d.file d.days
set_option maxHeartbeats 600000

variable (h : FullDamagesConsistency.History Id Party) (cut known : Moment)
@[noinline, nospecialize] def damageTest :=
  let f := h.file
  let established := ClaimTransfer.Statutory.Evidence.decided true known
  decide (h.property ≠ h.business ∧
    f.heads = [⟨h.property,f.ref.occurred,established,.actual (.established h.amount known)⟩,
      ⟨h.business,f.ref.occurred,established,.profit established h.trading⟩] ∧
    f.infringerIncome = some ⟨f.ref.occurred,established,.established h.gain known⟩ ∧
    f.prior404 = [] ∧ f.creditorConduct = [] ∧ f.limitTerms = none ∧
    f.limit = .full ∧ f.penalty = none ∧ cut.before f.ref.occurred = false ∧
    known.before cut = false ∧ f.completeThrough.before cut = false ∧
    (f.entries cut known).toOption = some h.entries)

theorem damage_exact : damageTest h cut known = true ↔
    (FullDamagesConsistency.model Id Party (Id × Nat)).admissible ⟨h,cut,known,()⟩ := by
  simp only [damageTest,decide_eq_true_iff,ok_option]
  rfl

variable (q : BookSanctions.Case Id Party) (c : CreditorFaultConsistency.History Id Party)
@[noinline, nospecialize] def faultTest :=
  let f := (BookLoss.baseline q).history
  decide ((LossReview.selected f q.interest.cut).toOption = some (some c.review) ∧
    c.review.ref = f.ref ∧ c.review.currency = f.market.currency) &&
  conductTest c q.interest.cut q.interest.knownThrough &&
  accepts (f.itemize q.interest.history.restored q.interest.cut q.interest.knownThrough)
    fun x => decide (x.2 = c.prior ∧ x.1.net = c.net)

theorem fault_exact : faultTest q c = true ↔ BookLoss.linked q c := by
  simp only [faultTest,BookLoss.linked,LossReview.aligned,Bool.and_eq_true,decide_eq_true_iff,
    ok_option,conduct_exact,accepts_iff,and_assoc]
  constructor
  · rintro ⟨a,b,e,f,⟨x,y⟩,run,hp,hn⟩
    change y = c.prior at hp
    subst y
    exact ⟨a,b,e,f,x,run,hn⟩
  rintro ⟨a,b,e,f,x,run,hn⟩
  exact ⟨a,b,e,f,(x,c.prior),run,rfl,hn⟩

end Desk

end Obligations.Audit.BookFill.Intake
