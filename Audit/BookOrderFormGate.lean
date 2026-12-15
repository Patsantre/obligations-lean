import Audit.BookOrderVoucherAmbiguity
import Audit.BookIntakeFormTests
import Audit.BookCoherenceTitle
import Audit.BookOrderRivalBuild
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def fields : Input P :=
  ⟨debtOf z.p,z.p.suretyPayment.day,z.cut,z.day,z.q.interest.cut.day,z.transfer⟩

def proceeds := total (s.lots.filter (includeAt z.transfer.effective o))

def archive : Archive P :=
  ⟨⟨[z.p],[rowAt z.p z.day z.transfer o s]⟩,[Events.raw z.bank],[z.q],
    match z.difference with
    | none => []
    | some n => [(bankId (Events.raw z.bank),n)]⟩

local notation "part" => initial z.p z.transfer o s
local notation "sale" => rowAt z.p z.day z.transfer o s

def localTest (a b : Nat) :=
  decide (z.q.reading = sarbash ∧ z.cash = proceeds z o s ∧ z.onDay = s.first.sold.day) &&
  Events.available (debtOf z.p) z.cut z.day sale &&
  Intake.otherTest z && Intake.within z &&
  Intake.review z.p z.q z.hearing z.cut z.day s.first.sold.day s.base a b (Summary.pool z.p s) &&
  Intake.resale z.p z.cut s.first.sold.day part z.transfer &&
  (Intake.account z.p z.cut part z.transfer z.deal).isSome

def read :=
  (Timed.compute z.p rows z.cut z.day z.q.interest.cut.day z.transfer o).bind fun data =>
  (due z.p z.p.opening).toOption.bind fun a =>
  (due z.p (first z.p)).toOption.bind fun b =>
    if localTest z o data.1 a b then some data.1 else none

theorem read_exact :
    read z rows o = some s ↔ ∃ n a b,
      Timed.compute z.p rows z.cut z.day z.q.interest.cut.day z.transfer o = some (s,n) ∧
      due z.p z.p.opening = .ok a ∧ due z.p (first z.p) = .ok b ∧ localTest z o s a b = true := by
  simp only [read,Option.bind_eq_some,Intake.ok_option]
  constructor
  · rintro ⟨⟨x,n⟩,h,a,i,b,j,k⟩
    split at k
    · cases k; exact ⟨n,a,b,h,i,j,by assumption⟩
    contradiction
  rintro ⟨n,a,b,h,i,j,k⟩
  exact ⟨(s,n),h,a,i,b,j,if_pos k⟩

end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
