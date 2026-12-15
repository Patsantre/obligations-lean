import Audit.BookCoheirBudget
namespace Obligations.Audit.BookCoheir
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookApportion BookCoincide
open StatutoryDebt (Holder HeirFact)
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)


variable (b : Budget)

def claims (z : Nat) (ks : List String) : List (Obligation String Nat) :=
  ks.bind fun i => demand i b.creditor (b.individual z i)

theorem ordinary (z : Nat) (ks : List String) : faithful (claims b z ks) := by
  induction ks with
  | nil => exact Or.inl rfl
  | cons i ks ih => exact (merge _ _).mpr ⟨demand_safe ..,ih⟩

theorem claim_at (z : Nat) (ks : List String) (q : BookParties.Query String Nat) :
    exactRights (claims b z ks) q ↔
      ∃ i ∈ ks, i ≠ b.creditor ∧ 0 < b.individual z i ∧ q.claimant = b.creditor ∧
        q.respondent = i ∧ q.content = .perform (b.individual z i) := by
  induction ks with
  | nil => simp [claims,exactRights]
  | cons i ks ih =>
    change exactRights (demand i b.creditor (b.individual z i) ++ claims b z ks) q ↔ _
    rw [rights,demand_exact,ih]
    constructor
    · rintro (h|⟨j,m,h⟩)
      · exact ⟨i,.head _,h⟩
      exact ⟨j,.tail _ m,h⟩
    rintro ⟨j,m,h⟩
    cases m with
    | head => exact .inl h
    | tail _ t => exact .inr ⟨j,t,h⟩

def single (i : String) (n : Nat) : Amounts := fun j => if j = i then n else 0

theorem single_sum (ks : List String) (h : distinct ks) (i : String) (n : Nat) :
    sum (single i n) ks = if i ∈ ks then n else 0 := by
  induction ks with
  | nil => simp [sum]
  | cons j js ih =>
    rw [sum,ih h.2]
    by_cases e : j = i
    · subst j; simp [single,h.1]
    simp [single,e,Ne.symm e]

theorem individual_exact (h : b.valid) (z : Nat) (e : z ≤ b.debt)
    (i : String) (m : i ∈ b.others) (n : Nat) :
    (∃ x, b.collects z x ∧ x i = n) ↔ n ≤ b.individual z i := by
  constructor
  · rintro ⟨x,ok,rfl⟩
    exact (limits _ h _ _ ok).2.2 i m
  intro le
  unfold Budget.individual at le
  refine ⟨single i n,⟨e,?_,?_,?_⟩,by simp [single]⟩
  · intro j _
    by_cases u : j = i
    · subst j; simp [single]; omega
    simp [single,u]
  · intro j no
    exact if_neg (by rintro rfl; contradiction)
  rw [single_sum _ h.1,if_pos m]
  omega

theorem external (h : b.valid) (z : Nat) (e : z ≤ b.debt)
    (x : Amounts) (ok : b.collects z x) :
    z + sum x b.others + (b.residual z - sum x b.others) = b.debt ∧
    x b.creditor = 0 ∧ x b.creditor + sum x b.others ≤ b.debt - z := by
  have le := ok.2.2.2
  have eq := (limits _ h _ _ ok).1
  unfold Budget.residual at *
  omega

end Obligations.Audit.BookCoheir
