import Audit.BookJointRecordsPool
import Audit.BookOrderFormCommonUnionCalendarCourtReduce
namespace Obligations.Audit.BookJointRecords
open PaymentAllocation BookImpute BookSeller BookLodgeClaims BookLodgeScale
open BookEarlySale (Edit awardDue awardData allocation)
open PersonalLiquidationConsistency (Sequence)
open BookLodgeTrace (File Stage)
open Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

inductive Field where
  | postedPrice | postedLoss | price | loss | total
  deriving DecidableEq

def amount (r : Result) : Field → Nat
  | .postedPrice => r.posted.first
  | .postedLoss => r.posted.second
  | .price => r.due.first
  | .loss => r.due.second
  | .total => r.due.total

theorem changeUnits (m : Nat) (r : Result) (field : Field) :
    amount (convert m r) field = m * amount r field := by
  cases field <;> first | rfl | exact sumUnits ..

inductive Record where
  | credit (low high : Nat)
  | remaining (low high : Nat)
  | stage (s : CaseStage)
  | phase (s : Stage)
  | order (o : Order)
  | band (field : Field) (low high denominator : Nat)
  deriving DecidableEq

def inside (v scale low high den : Nat) :=
  decide (0 < den ∧ scale*low ≤ den*v ∧ den*v ≤ scale*high)

def accepts (h : Dossier) (q : Record) (u : Outcome) : Bool :=
  let w := u.version
  let a := u.answer
  match q with
  | .credit l z => decide (l ≤ w.1 ∧ w.1 ≤ z)
  | .remaining l z => decide (l ≤ awardDue h.edit h.cash w.1 ∧ awardDue h.edit h.cash w.1 ≤ z)
  | .stage s => decide (a.category = s)
  | .phase s => decide (a.result.phase = s)
  | .order o => decide ((choose w.2).toOption = some o)
  | .band j l z d => inside (amount a.result j) a.multiplier l z d

theorem sameBand (m n x y l z d : Nat) (pm : 0 < m) (pn : 0 < n)
    (scale : n*x = m*y) : inside x m l z d = inside y n l z d := by
  have cross : n*(d*x) = m*(d*y) := by
    rw [Nat.mul_left_comm n,scale,Nat.mul_left_comm d]
  have lo : m*l ≤ d*x ↔ n*l ≤ d*y := by
    constructor
    · intro h
      have a := Nat.mul_le_mul_left n h
      rw [cross,Nat.mul_left_comm n m] at a
      exact Nat.le_of_mul_le_mul_left a pm
    intro h
    have a := Nat.mul_le_mul_left m h
    rw [← cross,Nat.mul_left_comm m n] at a
    exact Nat.le_of_mul_le_mul_left a pn
  have hi : d*x ≤ m*z ↔ d*y ≤ n*z := by
    constructor
    · intro h
      have a := Nat.mul_le_mul_left n h
      rw [cross,Nat.mul_left_comm n m] at a
      exact Nat.le_of_mul_le_mul_left a pm
    intro h
    have a := Nat.mul_le_mul_left m h
    rw [← cross,Nat.mul_left_comm m n] at a
    exact Nat.le_of_mul_le_mul_left a pn
  simp [inside,lo,hi]

variable (h : Dossier) (c : Context) (u : Outcome)

theorem equivalent105 (a : valid h c u) :
    ∃ v ∈ pool h, ∀ q, accepts h q v = accepts h q u := by
  obtain ⟨v,hit,w,stage,pm,pn,eq⟩ := cover105 h c u a
  refine ⟨v,hit,?_⟩
  intro q
  have ph := congrArg Result.phase eq
  change v.answer.result.phase = u.answer.result.phase at ph
  cases q with
  | band j l z d =>
    have scale := congrArg (fun r => amount r j) eq
    simp only [changeUnits] at scale
    exact sameBand _ _ _ _ _ _ _ pm pn scale
  | _ => simp [accepts,w,stage,ph]

def agrees (h : Dossier) (qs : List Record) (u : Outcome) := ∀ q ∈ qs, accepts h q u = true

def possible (h : Dossier) (c : Context) (u : Outcome) :=
  valid h c u ∧ linked h u

def feasible (h : Dossier) (c : Context) (qs : List Record) :=
  ∃ u, possible h c u ∧ agrees h qs u

open BookFill.Sales.Timed.OrderAudit.FromForm.Common.Union.Calendar.Court.Recovered

def explain (h : Dossier) (qs : List Record) := diagnose (accepts h) (pool h) qs

theorem explain105 (qs : List Record) :
    explain h qs = none ↔ feasible h c qs := by
  rw [explain,diagnose_exact]
  constructor
  · rintro ⟨u,hit,all⟩
    have a := sound105 h c u hit
    exact ⟨u,⟨a,linked105 h c u a⟩,all⟩
  rintro ⟨u,⟨a,_⟩,all⟩
  obtain ⟨v,hit,eq⟩ := equivalent105 h c u a
  exact ⟨v,hit,fun q m => (eq q).trans (all q m)⟩

theorem core105 (qs bad : List Record) (conflict : explain h qs = some bad) :
    (∀ q ∈ bad, q ∈ qs) ∧ ¬ feasible h c bad ∧
    ∀ q ∈ bad, ∃ u, possible h c u ∧ ∀ r ∈ bad, r ≠ q → accepts h r u = true := by
  obtain ⟨sub,no,essential⟩ := irreducible _ _ _ _ conflict
  refine ⟨sub,?_,?_⟩
  · rw [← explain105,explain,diagnose_exact]
    exact no
  intro q m
  obtain ⟨u,hit,all⟩ := essential q m
  have a := sound105 h c u hit
  exact ⟨u,⟨a,linked105 h c u a⟩,all⟩

end Obligations.Audit.BookJointRecords
