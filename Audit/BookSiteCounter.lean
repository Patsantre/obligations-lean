import Audit.BookSiteBank
namespace Obligations.Audit.BookSite
open Consistency Composition

open BankPayment WireConsistency WireBook PaymentAllocation PaymentComponents DesignatedPayment
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq B]

open BookFill BookFill.ChargeTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable (y : Block.values (tillBlock counter))
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "Solved" => Block.solved T BookReadings.sarbash (tillBlock counter) (tillSource counter) y

def exampleAt (w : Wire Nat String) (r : Reading) :
    Assessment (History BookWireTests.sales Nat String) Reading :=
  ⟨⟨BookWireTests.opening,w,BookWireTests.w.address,.first,150⟩,⟨1,0⟩,⟨1,0⟩,r⟩

theorem counter_facts (h : Solved) :
    (y .wire).place = "Москва" ∧ (y .wire).day = some (some 1) ∧
    (y .wire).debts = some (⟨0,0,2000,0⟩,⟨0,0,100,0⟩) := by
  obtain ⟨place,date,balances⟩ := (h .wire).1
  refine ⟨place,date,?_⟩
  rw [balances,date]
  rfl

theorem both_balances (h : Solved) :
    safeBalance counter.file.wires 1 .first = some (y .fee).result.remaining ∧
    safeBalance counter.file.wires 1 .second = some ⟨0,0,100,0⟩ ∧
    (y .wire).place = counter.transfer.wire.creditorOffice := by
  have booked := first_wire counter T BookReadings.sarbash y counter_link.checked h
  obtain ⟨_,_,_,z,_,bank,fee,_⟩ := booked
  obtain ⟨place,_,eq⟩ := counter_facts y h
  have same := congrArg Prod.fst (Option.some.inj (bank.symm.trans eq))
  dsimp only at same
  rw [fee,same]
  exact ⟨rfl,rfl,place⟩

private theorem equal (x v : Outcome String) (p : x.place = v.place) (d : x.day = v.day)
    (b : x.debts = v.debts) : x = v := by cases x; cases v; simp_all

set_option maxRecDepth 512
theorem compare_wire (o : Outcome String) (place : o.place = "Москва")
    (date : o.day = some (some 1)) (debts : o.debts = some (⟨0,0,2000,0⟩,⟨0,0,100,0⟩))
    (w : Wire Nat String) (r : Reading) :
    Witness bank (exampleAt w r) o ↔
      w.creditorOffice = "Москва" ∧ legalDay w r = some (some 1) := by
  constructor
  · rintro ⟨⟨p,d,_⟩,_⟩
    exact ⟨Eq.trans (Eq.symm p) place,Eq.trans (Eq.symm d) date⟩
  rintro ⟨office,legal⟩
  obtain ⟨z,sol⟩ := bank_realizable (exampleAt w r) (by change Surety.Moment.before ⟨1,0⟩ ⟨1,0⟩ = false; rfl)
  obtain ⟨p,d,b⟩ := sol.1
  change z.place = w.creditorOffice at p
  change z.day = legalDay w r at d
  have first := p.trans office
  have second := d.trans legal
  have third : z.debts = some (⟨0,0,2000,0⟩,⟨0,0,100,0⟩) := by
    rw [b,second]
    change some (balances (exampleAt w r).history 1 (some 1)) = _
    simp only [balances,exampleAt,BookWireTests.opening,BookWireTests.sales,BookPaymentLiabilityTests.b,
      Accounts.debt,Accounts.charges,other]
    rfl
  have eq : z = o := by
    exact equal _ _ (first.trans place.symm) (second.trans date.symm) (third.trans debts.symm)
  subst o
  exact sol

end Obligations.Audit.BookSite
