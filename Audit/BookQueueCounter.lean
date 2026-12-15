import Audit.BookQueueSeries
import Audit.BookLivingTests
namespace Obligations.Audit.BookQueue
open PaymentComponents CourtInterestSettlement

open Consistency Composition BookFill BookFill.ChargeTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable (y : Block.values (tillBlock counter))
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "Solved" => Block.solved T BookReadings.sarbash (tillBlock counter) (tillSource counter) y
local notation "D" => BookRevaluation.docket counter.file counter.days

def award := BookLoss.application D counter.file.limit (some 16) (y .cap).2

theorem limit (h : Solved) : award y = some (.ok ⟨7,16,7⟩) := by
  obtain ⟨_,_,_,_,_,_,_,choices⟩ := counter_test y h
  obtain ⟨_,_,_,_,_,_,_,_,ok,_⟩ := (choices 16).mpr rfl
  change BookLoss.consistent D counter.file.limit (some 16) (y .cap).2 at ok
  exact ok.1

theorem fee (h : Solved) :
    (y .fee).result.remaining = ⟨0,0,2000,0⟩ ∧ (y .fee).result.unapplied = 0 := by
  obtain ⟨_,_,_,z,run,_,paid,surplus,_⟩ := first_wire counter T BookReadings.sarbash y counter_link.checked h
  have mark := counter_link.checked.accepted.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨b,eq,settled⟩ := BookRevaluation.post _ _ _ _ counter.file.first mark
  rw [run] at eq
  cases eq
  rw [settled.2.1] at paid
  rw [settled.2.2.2.2.1] at surplus
  exact ⟨paid,surplus⟩

def priority (agreement : Option Priority) := agreement.getD statutory

def replay (agreement : Option Priority) :=
  (Debt.mk 30 20 2100 0).settle 150 (priority agreement) = (y .fee).result

theorem order_iff (h : Solved) (agreement : Option Priority) :
    replay y agreement ↔ (priority agreement).third = .principal := by
  obtain ⟨a,b⟩ := fee y h
  have e : (y .fee).result = ⟨⟨0,0,2000,0⟩,0⟩ := (Settlement.mk.injEq ..).mpr ⟨a,b⟩
  unfold replay
  rw [e]
  obtain ⟨i,j,k,x,u,v⟩ := priority agreement
  cases i <;> cases j <;> cases k <;> try contradiction
  all_goals simp [Debt.settle,Settlement.payPart,Debt.setAmount,Debt.amount]

def next (s : AmountsDue) : Opening :=
  ⟨⟨0,0,(y .payer).sellerPrincipal,0⟩,rfl,s⟩

def certain (paid : Nat) :=
  ∃ s, award y = some (.ok s) ∧
    ∃ r, posts (next y s) statutory paid r ∧ ∀ t, posts (next y s) statutory paid t → t = r

theorem certain_iff (h : Solved) (paid : Nat) :
    certain y paid ↔ paid ≤ 2000 ∨ 2030 ≤ paid := by
  obtain ⟨_,_,p,_⟩ := counter_test y h
  let d := next y ⟨7,16,7⟩
  have e : settledBySource d.sanctions (paid - d.ordinary.total) ↔ paid ≤ 2000 ∨ 2030 ≤ paid := by
    simp only [settledBySource,d,next,AmountsDue.total,Debt.total,p]
    simp only [or_false]
    omega
  rw [← e,← determinate d statutory]
  constructor
  · rintro ⟨s,a,r,_,unique⟩
    rw [limit y h] at a
    cases Except.ok.inj (Option.some.inj a)
    exact fun x z hx hz => (unique x hx).trans (unique z hz).symm
  intro uniq
  obtain ⟨x,hx⟩ := realizable d statutory paid
  exact ⟨_,limit y h,x,hx,fun t ht => uniq t x ht hx⟩

end Obligations.Audit.BookQueue
