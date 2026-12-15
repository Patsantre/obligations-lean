import Audit.BookFillExchangeScope
namespace Obligations.Audit.BookFill.ChargeTests
open BookReadings
open BookCashClaimantsTests (refund lodged)
open BookCashExchangeTests (sameDay)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def returned : ExchangeCase groupCase :=
  ⟨refund,lodged refund rfl,⟨rfl,rfl,rfl,by decide⟩,BookCashExchangeTests.terms,by decide⟩

def immediate : ExchangeCase groupCase :=
  ⟨sameDay,lodged sameDay rfl,⟨rfl,rfl,rfl,by decide⟩,BookCashExchangeTests.terms,by decide⟩

def noProof : ExchangeCase groupCase :=
  {immediate with clause := {immediate.clause with records := []}}

theorem workLink : Continuation returned repair := ⟨rfl,rfl,rfl,rfl⟩
theorem immediateLink : Continuation immediate repair := ⟨rfl,rfl,rfl,rfl⟩

local notation "J" => exchangeBlock String
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)

def active (e : ExchangeCase groupCase) (r : Profile) :=
  BookOmission.decision secondBill e.clause e.full e.order.asOf r

theorem restored_later (h : Block.solved T sarbash J (exchangeSource returned) y) :
    y .reciprocal 10 ∧ ¬ y .reciprocal 11 ∧ (y .condition).1 = .failed ∧
    (y .notice).effective = false ∧ (y .notice).incurred = some 0 := by
  obtain ⟨right,condition,result⟩ := exchange_read returned T sarbash y (by decide) h
  have eq : active returned sarbash = .ok (none,some 0) := rfl
  unfold active at eq
  rw [eq] at result
  exact ⟨(right _).mpr (by decide),fun pass => (by decide : ¬ (0 < 11 ∧ 11 ≤ returned.balance))
    ((right _).mp pass),condition,result.2.1,result.2.2.1⟩

theorem fees (r : Profile) (h : Block.solved T r J (exchangeSource immediate) y) :
    (y .condition).1 = .met 4 ∧ (y .notice).effective = true ∧
    (y .notice).incurred = (if r.notice54 then some 0 else none) := by
  obtain ⟨_,condition,result⟩ := exchange_read immediate T r y (by decide) h
  have eq : active immediate r = .ok (some 5,if r.notice54 then some 0 else none) := by
    unfold active BookOmission.decision BookOmission.check
    cases r.notice54 <;> rfl
  unfold active at eq
  rw [eq] at result
  exact ⟨condition,result.2.1,result.2.2.1⟩

theorem evidence_gap (h : Block.solved T sarbash J (exchangeSource noProof) y) :
    (y .condition).1 = .evidenceMissing ∧ active noProof sarbash = .error .evidenceMissing ∧
    y .reciprocal 10 := by
  obtain ⟨right,condition,_⟩ := exchange_read noProof T sarbash y (by decide) h
  exact ⟨condition,rfl,(right _).mpr (by decide)⟩

end Obligations.Audit.BookFill.ChargeTests
