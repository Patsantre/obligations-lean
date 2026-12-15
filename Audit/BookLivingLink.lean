import Audit.BookLivingSchedule
import Audit.BookYieldTests
namespace Obligations.Audit.BookLiving
open MaintenanceIndexation
open CurrencyClause (Nominal Rounding)

open Consistency MaintenanceConsistency MaintenancePayments BookExit
open PersonalLiquidationConsistency (Sequence)

variable {P : Type} [DecidableEq P] (a : Account P)

def initial : Positive := ⟨a.rest,a.positive⟩
def later : Positive := ⟨a.due-a.rest,Nat.sub_pos_of_lt a.smaller⟩

theorem installments :
    due (support a).history (t a 1).day .first = .ok a.rest ∧
    due (support a).history (t a 1).day .second = .ok (max (a.due-a.rest) a.rest) := by
  have one := (normalized .otherDirectSupport (by decide) 0 a.rest (initial a) (initial a)).mpr
    (by simp [initial])
  have two := (normalized .otherDirectSupport (by decide) a.rest (max (a.due-a.rest) a.rest)
    (initial a) (later a)).mpr (by simp [initial,later])
  change installmentAmount .otherDirectSupport a.rest _ _ _ = _ at one two
  have le : ¬ a.first+1 < a.first := by omega
  simp only [due,support,t,Award.ledgerThrough,List.foldlM,principal,Award.period,
    le,Nat.lt_irrefl,if_false,bind,Except.bind,pure,Except.pure]
  unfold standard localLevel initial later at *
  rw [one,two]
  simp [Except.mapError,Except.map]

theorem termination (s : Sequence) :
    supportLaw a s ↔ a.due-a.rest = 3 ∧ a.rest ≤ 3 := by
  rw [support_exact,(installments a).1,(installments a).2,Except.ok.injEq]
  simp only [true_and,Except.ok.injEq]
  omega

open Consistency.Composition
open BookFill BookFill.ChargeTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Levels where
  old : Positive
  now : Positive

def changed (l : Levels) :=
  let v := support BookCashExitTests.account
  let b := v.history.award
  {v with history := {v.history with award := {b with
    first := {b.first with method := standard l.old l.old 0}
    second := {b.second with method := standard l.old l.now 2}}}}

def preserves (l : Levels) := 2*l.now.val = 3*l.old.val

theorem second (l : Levels) :
    due (changed l).history 14 .second = .ok 3 ↔ preserves l := by
  let m := standard l.old l.now 2
  have eq := indexed .otherDirectSupport (by decide) 2 2 3 l.old l.now none
  simp only [Option.getD,Nat.zero_mul,Nat.max_zero,Nat.max_self] at eq
  have h : due (changed l).history 14 .second = .ok 3 ↔
      installmentAmount .otherDirectSupport 2 m none .exact = .ok 3 := by
    change ((installmentAmount .otherDirectSupport 2 m none .exact).mapError
      MaintenancePayments.Issue.indexation).map (fun n => n - (0-0)) = .ok 3 ↔ _
    cases installmentAmount .otherDirectSupport 2 m none .exact <;> simp [Except.mapError,Except.map]
  rw [h,eq]
  unfold preserves
  have g := l.old.property
  omega

variable (part objected intact yes : Bool) (seq : Sequence)
local notation "F" => finish part objected intact yes seq
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited

theorem shared (z : FinalAnswers String) (fin : finalSolved F T BookReadings.sarbash z)
    (law : finalLaw F BookReadings.sarbash z) (l : Levels) :
    Witness maintenance (changed l) (z .support) ↔ preserves l := by
  have b : (z .support).balances .second = .ok 3 := law.2.1.trans (congrArg Except.ok law.2.2.1)
  have f : (z .support).balances .first = .ok 2 := law.1
  rw [← second]
  constructor
  · intro h
    exact (h.1.2.2 .second).symm.trans b
  intro h
  obtain ⟨x,v⟩ := maintenance_realizable (changed l) (by change Surety.Moment.before _ _ = false; rfl)
  have one : due (changed l).history 14 .first = .ok 2 := by
    have q := (indexed .otherDirectSupport (by decide) 2 0 2 l.old l.old none).mpr (by simp)
    change ((installmentAmount .otherDirectSupport 2 (standard l.old l.old 0) none .exact).mapError
      MaintenancePayments.Issue.indexation).map (fun n => n - (0-0)) = .ok 2
    rw [q]; rfl
  have p : x.payer = (z .support).payer := v.1.1.trans (fin .support).1.1.symm
  have r : x.recipient = (z .support).recipient := v.1.2.1.trans (fin .support).1.2.1.symm
  have g : x.balances = (z .support).balances := by
    funext i
    rw [v.1.2.2]
    cases i
    · exact one.trans f.symm
    exact h.trans b.symm
  have same : x = (z .support) := by
    generalize z .support = y at p r g ⊢
    cases x; cases y; simp only [MaintenanceConsistency.Outcome.mk.injEq]; exact ⟨p,r,g⟩
  rw [← same]
  exact v

end Obligations.Audit.BookLiving
