import Audit.BookFillTillScope
import Audit.BookCashTests
namespace Obligations.Audit.BookFill.ChargeTests
open BookSanctionTests BookReadings
local notation "Q" => ctx policy
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def counter : Till String Nat :=
  ⟨Nat,String,Unit,Nat,BookWireTests.sales,BookCashTests.d,BookCashTests.cash,
   BookCashTests.a,BookCashTests.z,BookCashTests.days,BookCashTests.refusalCase,BookWireTests.one⟩

theorem counter_link : TillLink counter Q :=
  ⟨⟨rfl,BookCashTests.admitted,BookCashTests.separate,.head _,rfl,rfl⟩,rfl,rfl,rfl⟩

local notation "J" => tillBlock counter
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)
theorem counter_test (h : Block.solved T sarbash J (tillSource counter) y) :
    (y .recipient).credited = 1000 ∧ (y .payer).acquiredPrincipal = 1000 ∧
    (y .payer).sellerPrincipal = 2000 ∧ (y .wire).day = some (some 1) ∧
    (y .fee).debit = 159 ∧ (y .fee).result.remaining.principal = 2000 ∧
    (y .currency).2.2.rubles = .ok 2100 ∧
    (∀ n, tillLaw counter y (some n) ↔ n = 16) := by
  have filed := BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl
  have choices := till_exact counter T y Q counter_link h
  obtain ⟨wire,_,credit,post,seller,acquired,_⟩ :=
    (choices (some 16)).mpr ((filed _).mpr rfl)
  obtain ⟨rate,day,fee,z,run,_,paid,_⟩ := wire
  rw [post] at seller
  rw [seller] at acquired
  refine ⟨credit,acquired,seller,day,fee,?_,rate,?_⟩
  · rw [paid]
    have mark := counter_link.checked.accepted.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨b,eq,settled⟩ := BookRevaluation.post _ _ _ _ counter.file.first mark
    rw [run] at eq
    cases eq
    rw [settled.2.1]
    rfl
  intro n
  rw [choices,filed]
  simp
end Obligations.Audit.BookFill.ChargeTests
