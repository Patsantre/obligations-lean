import Audit.RedressReview
import Audit.AllocationRegistry

namespace Obligations.Audit.RedressSearch
open IndependentGuarantee Variation GuarantorLiability GuaranteeResponse
open RedressRecords RedressDossier RedressReplay RedressInclusive
open Consistency Composition ParagraphSources AllocationSearch
open ReturnCapacity (sum)
variable {K P I J H R : Type} [DecidableEq K] [DecidableEq P]
variable (f : File K P) (t : Moment) (s : State K P) (cap : Nat) (archive : List (Row K P))
    (ids : List I) (proc : I → Proceedings K P) (facts : I → Evidence K P)
    (rate : I → Interest) (basis : I → Basis K P)

def base : Bounds I := ⟨fun _ => 0,claims t s archive proc basis⟩
def target (past : Nat) := min (sum (claims t s archive proc basis) ids)
  (cap - fixed archive past ids basis)

/-- Связь между планом и всеми исходными расчётами § 22 на одном архиве. -/
def Actual (x : I → Nat) :=
  ∀ i ∈ ids, ∃ out,
    let e := reserve (facts i) (reserved ids basis x i)
    assess f (proc i) e (rate i) t = .ok out ∧
    out.performance = (basis i).performance ∧ RedressPool.net out = x i ∧
    RedressCharge.External f (proc i) e t s out (.includingPrincipal cap)
      (sum RedressPool.paid archive - out.satisfied) (basis i).above archive

variable (past : Nat)
theorem balance (posted : f.principalPaid t = .ok past)
    (h : ∀ i ∈ ids, RedressInclusive.Ready f (proc i) (facts i) t (rate i) s cap (basis i) archive)
    (g : ∀ i ∈ ids, Grounded (facts i) (basis i)) (x : I → Nat) :
    Actual f t s cap archive ids proc facts rate basis x ↔
      Fits ids (base t s archive proc basis) x ∧
        sum x ids = target t s cap archive ids proc basis past := by
  have eq := (RedressInclusive.feasible _ _ _ _ _ _ _ _ _ _ _ x posted h).trans
    (RedressPool.exact_pool ..)
  constructor
  · intro real
    have runs : RedressInclusive.Runs f t ids proc facts rate basis x := by
      intro i m
      obtain ⟨z,ok,perf,n,_⟩ := real i m
      exact ⟨z,ok,perf,n⟩
    obtain ⟨le,total⟩ := eq.mp runs
    exact ⟨fun i m => ⟨Nat.zero_le _,le i m⟩,total⟩
  · rintro ⟨ok,total⟩ i m
    obtain ⟨z,hz,perf,n⟩ := eq.mpr ⟨fun j mem => (ok j mem).2,total⟩ i m
    exact ⟨z,hz,perf,n,RedressInclusive.registered _ _ _ _ _ _ _ _ _ (h i m) (g i m) _ _ hz⟩

variable [DecidableEq I] (js : List J) (rows : J → List (Bounds I))
    (apps : Applications J H R (I → Nat)) (domain : Assessment H R → Prop) (a : Assessment H R)

def plans : List (I → Nat) :=
  if RedressReview.check f t cap archive ids proc facts basis then
    search ids (target t s cap archive ids proc basis ((f.principalPaid t).toOption.getD 0))
      rows js (base t s archive proc basis)
  else []

def Possible (_ : Assessment H R) (x : I → Nat) :=
  Reviewed t ids proc facts f ∧
  (∃ n, f.principalPaid t = .ok n ∧ fixed archive n ids basis + sum x ids ≤ cap) ∧
  Actual f t s cap archive ids proc facts rate basis x

theorem legal (review : Reviewed t ids proc facts f)
    (posted : f.principalPaid t = .ok past) (le : fixed archive past ids basis ≤ cap)
    (h : ∀ i ∈ ids, RedressInclusive.Ready f (proc i) (facts i) t (rate i) s cap (basis i) archive)
    (g : ∀ i ∈ ids, Grounded (facts i) (basis i)) :
    AllocationRegistry.Valid ids (target t s cap archive ids proc basis past)
      (base t s archive proc basis) (Possible f t s cap archive ids proc facts rate basis) a := by
  intro x
  rw [← balance _ _ _ _ _ _ _ _ _ _ _ posted h g]
  constructor
  · exact fun v => v.2.2
  · intro ok
    have val := ((balance _ _ _ _ _ _ _ _ _ _ _ posted h g x).mp ok).2
    have room : sum x ids ≤ cap - fixed archive past ids basis :=
      Nat.le_trans (Nat.le_of_eq val) (Nat.min_le_right ..)
    exact ⟨review,⟨past,posted,by omega⟩,ok⟩

theorem certified
    (h : ∀ i ∈ ids, RedressInclusive.Ready f (proc i) (facts i) t (rate i) s cap (basis i) archive)
    (g : ∀ i ∈ ids, Grounded (facts i) (basis i))
    (all : ∀ j, (apps.part j).applies a → j ∈ js)
    (covered : AllocationRegistry.Coverage ids js rows apps
      (Possible f t s cap archive ids proc facts rate basis) a) :
    let results := plans f t s cap archive ids proc facts basis js rows
    let accepts := Witness (Family.model apps.atParagraph domain
      (Possible f t s cap archive ids proc facts rate basis)) a
    (∀ x ∈ results, accepts x) ∧ ((∃ x, x ∈ results) ↔ ∃ x, accepts x) := by
  dsimp only [plans]
  split
  · rename_i pass
    rw [RedressReview.check,Bool.and_eq_true,RedressDossier.check_ok] at pass
    obtain ⟨review,test⟩ := pass
    have d := RedressRoster.distinct_ids ids proc review.roster.unique
    cases posted : f.principalPaid t with
    | error err => rw [posted] at test; contradiction
    | ok n =>
      simp only [posted,decide_eq_true_eq] at test
      have valid := legal f t s cap archive ids proc facts rate basis n a review posted test h g
      exact ⟨AllocationRegistry.found _ _ _ _ _ _ _ _ _ d all valid covered,
        AllocationRegistry.exact _ _ _ _ _ _ _ _ _ d all valid covered⟩
  · rename_i bad
    refine ⟨fun _ m => (by cases m),⟨?_,?_⟩⟩
    · rintro ⟨_,m⟩
      cases m
    · rintro ⟨x,w⟩
      obtain ⟨⟨review,⟨n,posted,bound⟩,_⟩,_⟩ := (Family.witness_iff ..).mp w
      apply False.elim
      apply bad
      simp only [RedressReview.check,Bool.and_eq_true,RedressDossier.check_ok,posted,decide_eq_true_eq]
      exact ⟨review,Nat.le_trans (Nat.le_add_right ..) bound⟩

end Obligations.Audit.RedressSearch
