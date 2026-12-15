import Audit.ActFunding

namespace Obligations.Audit.ActFunding
open Consistency Composition ActPaymentModel ActPayments CourtArchiveRealization
open CourtAwardParagraphs Damages
open ReturnCapacity (sum distinct)
open Surety (Moment)
variable {K P I T A : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]

theorem erase_sum {X : Type} [DecidableEq X] (f : X → Nat) (x : X) (ys : List X) (m : x ∈ ys) :
    f x + sum f (ys.erase x) = sum f ys := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    by_cases h : y = x
    · subst y; simp [List.erase,sum]
    · have h' : x ≠ y := Ne.symm h
      have u := ih (by simpa [h'] using m)
      have b : (y == x) = false := by simp [h]
      simp [List.erase,b,sum]
      omega

theorem equal_sum {X : Type} [DecidableEq X] (f : X → Nat) (xs ys : List X)
    (ok : matched xs ys = true) : sum f xs = sum f ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    simp only [matched,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [sum,ih _ ok.2,erase_sum _ _ _ ok.1]

def value (c : Credit K) (r : Receipt K P) := if r.credit == c then r.amount else 0

theorem credits (c : Credit K) (rs : List (Receipt K P)) : sumCredits rs c = sum (value c) rs := by
  have aux (n : Nat) : rs.foldl (fun n r => if r.credit == c then n+r.amount else n) n =
      n + sum (value c) rs := by
    induction rs generalizing n with
    | nil => rfl
    | cons r rs ih =>
      rw [List.foldl_cons,ih,sum,value]
      split <;> omega
  exact (aux 0).trans (Nat.zero_add _)

variable (resolve : A → I) (a : Case K P I T)

def portion (i : I) (d : Observation) (c : Credit K) (p : Part K P A) :=
  if resolve p.alias = i ∧ d.cut.before p.row.when = false ∧
     d.known.before p.row.known = false ∧ p.row.credit = c then cost p else 0

theorem selected (i : I) (d : Observation) (c : Credit K) (ps : List (Part K P A)) :
    sum (value c) (select resolve i d c ps) = sum (portion resolve i d c) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : resolve p.alias = i ∧ d.cut.before p.row.when = false ∧
        d.known.before p.row.known = false ∧ p.row.credit = c
    · obtain ⟨e,b,k,f⟩ := h
      unfold select at ih ⊢
      simp only [List.filter,e,b,k,f,decide_eq_true rfl,Bool.not_false,Bool.and_self,beq_self_eq_true,
        List.map_cons,sum,ih]
      simp [portion,e,b,k,f,value,cost]
    · have b : (decide (resolve p.alias = i) && !d.cut.before p.row.when &&
          !d.known.before p.row.known && p.row.credit == c) = false := by
        apply Bool.eq_false_iff.mpr
        simpa [and_assoc] using h
      simp [select,List.filter,b,sum,portion,h] at ih ⊢
      exact ih

theorem aligned (i : I) (f : File K P) (d : Observation) (ps : List (Part K P A)) (c : Credit K)
    (ok : aligns resolve f d ps i c = true) :
    ∃ rs, f.entries d.cut d.known (· == c) = .ok rs ∧
      sumCredits rs c = sum (portion resolve i d c) ps := by
  unfold aligns at ok
  split at ok
  · contradiction
  · rename_i rs e
    exact ⟨rs,e,(credits ..).trans ((equal_sum _ _ _ ok).trans (selected ..))⟩

end Obligations.Audit.ActFunding
