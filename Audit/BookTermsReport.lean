import Audit.BookTermsFees
import Audit.BookRanksTests
namespace Obligations.Audit.BookTerms
open Consistency Composition

open BookFill BookFill.ChargeTests BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values (exchangeBlock String))

def publish (e : ExchangeCase groupCase) (r : Profile) (paid : Nat) :
    Except ConditionalPerformance.Issue (Bool × Option Balance) :=
  match ChargeTests.active e r with
  | .error reason => .error reason
  | .ok _ => .ok ((y .notice).effective,settle (y .notice).incurred paid)

def noticeReport := ∀ paid, publish y returned sarbash paid = .ok (false,some ⟨0,0,paid⟩)

theorem notice_exact (h : Block.solved T sarbash (exchangeBlock String) (exchangeSource returned) y) :
    noticeReport y := by
  obtain ⟨_,_,_,off,zero⟩ := restored_later y h
  intro paid
  have eq : ChargeTests.active returned sarbash = .ok (none,some 0) := rfl
  simp [publish,eq,off,zero,settle]

theorem missing_report (h : Block.solved T sarbash (exchangeBlock String) (exchangeSource noProof) y) :
    (y .notice).incurred = some 0 ∧ ∀ paid, publish y noProof sarbash paid = .error .evidenceMissing := by
  exact ⟨((h .notice).2 () .payment (.fee 0) rfl),fun _ => by simp [publish,(evidence_gap y h).2.1]⟩

theorem immediate_report (r : Profile)
    (h : Block.solved T r (exchangeBlock String) (exchangeSource immediate) y) (paid : Nat) :
    publish y immediate r paid = .ok (true,if r.notice54 then some ⟨0,0,paid⟩ else none) := by
  obtain ⟨_,on,charge⟩ := fees y r h
  have eq : ChargeTests.active immediate r = .ok (some 5,if r.notice54 then some 0 else none) := by
    unfold ChargeTests.active BookOmission.decision BookOmission.check
    cases r.notice54 <;> rfl
  cases b : r.notice54 <;> simp [publish,eq,on,charge,b,settle]

variable (z : Block.values (tillBlock counter))
def wireReport :=
  (z .fee).fee = 9 ∧ (z .fee).debit = 150 + (z .fee).fee ∧
  (z .fee).result.remaining.principal = 2000 ∧ (z .currency).2.2.rubles = .ok 2100

theorem wire_exact (h : Block.solved T sarbash (tillBlock counter) (tillSource counter) z) :
    wireReport z := by
  obtain ⟨_,_,_,_,debit,rest,rate,_⟩ := counter_test z h
  have cost : 9 = (z .fee).fee := by have e : (z .fee).debit = 150 + (z .fee).fee := (h .fee).1.2.1; omega
  exact ⟨cost.symm,by rw [← cost,debit],rest,rate⟩

end Obligations.Audit.BookTerms
