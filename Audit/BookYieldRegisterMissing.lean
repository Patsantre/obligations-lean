import Audit.BookYieldRegisterLedger
namespace Obligations.Audit.BookYieldRegister
open InterestForUse UseInterestConsistency PaymentComponents Consistency Composition
open CurrencyClause (Nominal Rounding Medium)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem inRange (i n : Nat) : i ∈ List.range n ↔ i < n := by
  have loop (k : Nat) (ns : List Nat) :
      i ∈ List.range.loop k ns ↔ i < k ∨ i ∈ ns := by
    induction k generalizing ns with
    | zero => simp [List.range.loop,Nat.not_lt_zero]
    | succ k ih =>
      rw [List.range.loop,ih,List.mem_cons]
      by_cases a : i ∈ ns <;> simp [a] <;> omega
  simp [List.range,loop]

def sumStep (base : Nat) (r : Regime) (c : Nat → Day) (start : Nat)
    (sum : Nominal) (offset : Nat) : Except Issue Nominal := do
  return add sum (← interestOnDay base r (c (start+offset+1)))

def missing (r : Regime) (day : Day) :=
  day.specificBps = none ∧
    ((r.benchmark = some .refinancing ∧ day.refinancingBps = none) ∨
     (r.benchmark = some .keyRate ∧ day.keyBps = none))

theorem rateExact (r : Regime) (day : Day) :
    r.rate day = .error .rateMissing ↔ missing r day := by
  unfold missing Regime.rate
  cases r.benchmark with
  | none => simp
  | some b =>
    cases b <;> cases day.specificBps <;>
      cases day.refinancingBps <;> cases day.keyBps <;> simp [Option.orElse,Option.elim]

theorem onlyIssue (r : Regime) (day : Day) (e : Issue) (h : r.rate day = .error e) :
    e = .rateMissing := by
  unfold Regime.rate at h
  split at h
  · contradiction
  cases hq : day.specificBps with
  | some k => simp [hq,Option.orElse,Option.elim] at h
  | none =>
    rename_i b _
    cases b <;> cases a : day.refinancingBps <;> cases z : day.keyBps <;>
      simp [hq,Option.orElse,Option.elim,a,z] at h <;> exact h.symm

variable (base : Nat) (r : Regime) (c : Nat → Day) (s : Nat)

theorem sumMissing (days : List Nat) (acc : Nominal) :
    days.foldlM (sumStep base r c s) acc = .error .rateMissing ↔
      base ≠ 0 ∧ ∃ i ∈ days, missing r (c (s+i+1)) := by
  induction days generalizing acc with
  | nil => simp [List.foldlM,pure,Except.pure]
  | cons i days ih =>
    rw [List.foldlM]
    by_cases z : base = 0
    · have k : sumStep base r c s acc i = .ok (add acc 0) := by
        simp [sumStep,interestOnDay,z,pure,Except.pure,bind,Except.bind]
      rw [k]
      change days.foldlM _ _ = _ ↔ _
      rw [ih]
      simp [z]
    have step : (∃ j ∈ i::days, missing r (c (s+j+1))) ↔
        missing r (c (s+i+1)) ∨ ∃ j ∈ days, missing r (c (s+j+1)) := by
      simp only [List.mem_cons]
      constructor
      · rintro ⟨j,rfl|a,b⟩
        · exact Or.inl b
        exact Or.inr ⟨j,a,b⟩
      rintro (h|⟨j,a,b⟩)
      · exact ⟨i,Or.inl rfl,h⟩
      exact ⟨j,Or.inr a,b⟩
    rw [and_iff_right z,step,← rateExact]
    cases h : r.rate (c (s+i+1)) with
    | error e =>
      have := onlyIssue _ _ e h
      subst e
      simp [sumStep,interestOnDay,z,h,bind,Except.bind,pure,Except.pure]
    | ok k =>
      have eq : sumStep base r c s acc i = .ok (add acc (dailyAmount base k (c (s+i+1)).year)) := by
        simp [sumStep,interestOnDay,z,h,pure,Except.pure,bind,Except.bind]
      rw [eq]
      simp [bind,Except.bind,ih,z]

theorem daysMissing (d : Nat) :
    accrueDays s d (fun i => interestOnDay base r (c i)) = .error .rateMissing ↔
      base ≠ 0 ∧ ∃ i, s < i ∧ i ≤ d ∧ missing r (c i) := by
  by_cases rev : d < s
  · simp [accrueDays,rev,throw,MonadExcept.throw,bind,Except.bind]
    omega
  have eq : accrueDays s d (fun i => interestOnDay base r (c i)) =
      (List.range (d-s)).foldlM (sumStep base r c s) (.whole 0) := by
    simp [accrueDays,rev,pure,Except.pure,bind,Except.bind]
    rfl
  rw [eq,sumMissing]
  apply and_congr_right
  intro _
  simp only [inRange]
  constructor
  · rintro ⟨i,a,h⟩
    exact ⟨s+i+1,by omega,by omega,h⟩
  rintro ⟨i,a,b,h⟩
  exact ⟨i-s-1,by omega,by rwa [show s+(i-s-1)+1 = i by omega]⟩

end Obligations.Audit.BookYieldRegister
