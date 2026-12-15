import Audit.BookFillFinalScope
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookExit hiding t
variable {P : Type} [DecidableEq P]
variable (f : Finale P) (t : BookReadings.Terms) (r : Profile)
local notation "A" => f.account
local notation "N" => f.notice
local notation "B" => f.book
local notation "D" => f.date
local notation "V" => f.provider
local notation "E" => f.vote

variable {Bank : Type} [DecidableEq Bank] (till : Till P Bank) (job : WorkCase P)
structure FinalLink : Prop where
  key : f.account.key = ⟨job.contract,job.file.work,job.file.buyer,job.file.seller⟩
  contract : job.contract = till.sales.second.id
  provider : f.provider = job.flow.guarantor
  rival : f.rival = job.flow.senior
  date : f.account.first = job.hearing.day + 5
  due : f.account.due + job.flow.paid = BookWork.lossBy job.file job.quote job.spot job.method
  retained : f.assignment.retained = (till.after.debts till.cash.tender.contract).principal
  notice : f.assignment.notice.id = f.notice.id

variable (a : (workBlock P).values) (b : (tillBlock till).values) (x : FinalAnswers P)

def finalBalance :=
  (x .title).principalBalance = (a .extra).1.primary ∧
  x .risk .award = .ok (a .extra).1.primary ∧
  x .risk .balance = .ok (x .title).coveredDue ∧
  (x .title).coveredDue + (x .endings .beforeBoth).1 = (a .extra).1.primary ∧
  f.assignment.retained = (b .payer).sellerPrincipal ∧
  (b .payer).sellerPrincipal + (x .assigned).2 + (x .assigned).1 =
    f.assignment.retained + f.assignment.holderBefore

theorem final_balance (link : FinalLink f till job) (work : workConclusions job a)
    {choice : Option Nat} (cash : tillLaw till b choice) (law : finalLaw f r x) :
    finalBalance f till a b x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,sum,_⟩ := work
  obtain ⟨_,_,_,post,held,_⟩ := cash
  obtain ⟨_,_,before,_,_,_,award,left,_,_,_,applied,remains,_,face,covered,_⟩ := law
  have debt := Nat.add_right_cancel (link.due.trans sum.symm)
  have retained := link.retained
  rw [post] at held
  have amount := retained.trans held.symm
  have smaller := f.account.smaller
  unfold finalBalance
  rw [face,covered,before,applied,remains,← debt,← amount]
  exact ⟨rfl,award,left,by omega,rfl,AssignedSetoff.sharesAfterSetoff _⟩

end Obligations.Audit.BookFill
