import Audit.RedressDossier
import Audit.RedressInclusive

namespace Obligations.Audit.RedressReview
open IndependentGuarantee Variation GuarantorLiability GuaranteeResponse
open RedressRecords RedressDossier RedressReplay RedressInclusive
open ReturnCapacity (sum)
variable {K P I : Type} [DecidableEq K] [DecidableEq P]
variable (f : File K P) (t : Moment) (s : State K P) (cap : Nat) (archive : List (Row K P))
    (ids : List I) (proc : I → Proceedings K P) (facts : I → Evidence K P)
    (rate : I → Interest) (basis : I → Basis K P)

def check : Bool :=
  RedressDossier.check t ids proc facts f &&
    match f.principalPaid t with
    | .error _ => false
    | .ok past => decide (fixed archive past ids basis ≤ cap)

def Solution :=
  Reviewed t ids proc facts f ∧
  ∃ past assign, f.principalPaid t = .ok past ∧
    fixed archive past ids basis + sum assign ids ≤ cap ∧
    ∀ i ∈ ids, ∃ out,
      let e := reserve (facts i) (reserved ids basis assign i)
      assess f (proc i) e (rate i) t = .ok out ∧
      out.performance = (basis i).performance ∧ RedressPool.net out = assign i ∧
      RedressCharge.External f (proc i) e t s out (.includingPrincipal cap)
        (sum RedressPool.paid archive - out.satisfied) (basis i).above archive

theorem exact [DecidableEq I]
    (h : ∀ i ∈ ids, RedressInclusive.Ready f (proc i) (facts i) t (rate i) s cap (basis i) archive)
    (g : ∀ i ∈ ids, Grounded (facts i) (basis i)) :
    check f t cap archive ids proc facts basis = true ↔
      Solution f t s cap archive ids proc facts rate basis := by
  rw [check,Bool.and_eq_true,RedressDossier.check_ok]
  constructor
  · rintro ⟨review,limit⟩
    have d := RedressRoster.distinct_ids ids proc review.roster.unique
    cases posted : f.principalPaid t with
    | error err => rw [posted] at limit; contradiction
    | ok past =>
      simp only [posted,decide_eq_true_eq] at limit
      obtain ⟨a,ok,run⟩ := (joint _ _ _ _ _ _ _ _ _ _ _ d posted h g).mp limit
      exact ⟨review,past,a,posted,ok,run⟩
  · rintro ⟨review,past,a,posted,ok,_⟩
    refine ⟨review,?_⟩
    simp only [posted,decide_eq_true_eq]
    exact Nat.le_trans (Nat.le_add_right ..) ok

end Obligations.Audit.RedressReview
