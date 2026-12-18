import B5Dispatch
import Audit.Trial272.Future
import Audit.Trial272.Exchange
import Audit.Trial272.IndemnityCases
namespace B5.Details

open Obligations Obligations.Audit Trial272
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

section Late
open Obligations.ClaimTransfer.Future

def oneDesignation (f k id : Nat) : Register Nat :=
  {completeThrough := ⟨12,0⟩,designations := [⟨1,2,id,⟨f,0⟩,⟨k,0⟩⟩]}

def view (f k id effective asOf : Nat) :=
  (oneDesignation f k id).identifies 1 3 (.register 2) ⟨effective,0⟩ ⟨asOf,0⟩

theorem noSelectionYet (id k asOf : Nat) :
    view 8 k id 7 asOf = .error .identityEvidence := by rfl

theorem atSelection (id asOf : Nat) :
    view 8 7 id 8 asOf = .error .chronology := by rfl

theorem regular :
    view 8 8 3 8 8 = .ok true ∧ view 8 10 3 8 8 = .error .identityEvidence ∧
    view 7 7 3 7 8 = .ok true ∧ view 7 7 8 7 8 = .ok false :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- В контрольной программе на тех же данных виден результат среза,
а не пригодность журнала для любого следующего обращения. -/
theorem beforeAndAfter :
    let ev := hearing Future.P182.docketKey [8,7,3] 7 8 0
    Future.P182.actual ev = [[2,0,0,0]] ∧
    Future.P182.separate ev = [[2,0,0,0]] ∧
    conflicts 182 [8,7,3] = [15] ∧
    conflicts 182 [7,7,3] = [] ∧
    conflicts 182 [8,10,3] = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
end Late

section Notice
open BookTrigger UnilateralExercise ConditionalPerformance PerformanceTerm

/-- Любые истории триггеров и любые справки о полноте. -/
theorem earlyOrLate (xs : List Trigger) (fs : List AbsenceFinding) (d cut k : Nat)
    (lack : d < 15 ∨ cut < d + 2) :
    ¬ exercised lease (delivered d) xs fs 15 cut k := by
  intro h
  obtain ⟨⟨e,he,hl⟩,hk,hc,_⟩ := (exercise_iff ..).mp h
  have eq : d = e := Option.some.inj he
  have eq' : d+2 = k := Option.some.inj hk
  omega

theorem absentDelivery (xs : List Trigger) (fs : List AbsenceFinding) (cut k : Nat) :
    ¬ exercised lease ⟨(),.undelivered,true,false⟩ xs fs 15 cut k := by
  intro h
  obtain ⟨⟨e,he,_⟩,_⟩ := (exercise_iff ..).mp h
  cases he

theorem eventRecorded (xs : List Trigger) (fs : List AbsenceFinding) (n : Notice lease)
    (cut k : Nat) (occurred : byDate xs cut 15) :
    ¬ exercised lease n xs fs 15 cut k :=
  fun h => ((exercise_iff ..).mp h).2.2.2.1 occurred

def at23 (d occ cover : Nat) :=
  Exchange.P078.actual (hearing Exchange.P078.docketKey [d,occ,cover] 23 25 0)

theorem twoAccounts :
    at23 21 1 1 = [[0,0,0]] ∧ at23 21 1 0 = [[0,0,0]] ∧
    at23 21 0 1 = [[0,1,23]] ∧ at23 21 0 0 = [[1,0,0]] ∧
    at23 14 0 0 = [[1,0,0]] ∧ at23 0 0 0 = [[1,0,0]] ∧
    at23 15 0 1 = [[0,1,17]] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Notice

section Review
open IndemnityCases
theorem independentGross (r : Option (Indemnity.Review String String)) (d : Nat) :
    ({corporate with review := r}).contractAmount (t 16) (t d) =
    corporate.contractAmount (t 16) (t d) := by rfl

theorem gross20 (r : Option (Indemnity.Review String String)) :
    ({corporate with review := r}).contractAmount (t 16) (t 20) = .ok 80000 :=
  (independentGross r 20).trans rfl

theorem rulingAndOpen :
    (enlarged no (some 65000)).awarded (t 16) (t 20) = .error .ruling ∧
    (enlarged yes none).awarded (t 16) (t 20) = .error .ruling ∧
    (enlarged yes (some 65000)).awarded (t 16) (t 19) = .error .ruling ∧
    (enlarged no (some 65000)).balance (t 16) (t 19) = .ok 55000 ∧
    (enlarged yes (some 65000)).balance (t 16) (t 20) = .ok 40000 ∧
    (enlarged yes (some 80000)).balance (t 16) (t 20) = .ok 55000 ∧
    (enlarged no (some 80000)).balance (t 16) (t 20) = .ok 55000 ∧
    corporate.balance (t 16) (t 20) = .ok 55000 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem droppedJudgment (i r : Nat) :
    P247.actual (hearing P247.docketKey [0,i,r] 16 20 0) = [[80000,80000,55000,0]] := rfl
end Review
end B5.Details
