import Audit.ActFundingCash

namespace Obligations.Audit.ActFunding
open Consistency Composition ActPaymentModel ActPayments CourtArchiveRealization
open CourtAwardParagraphs Damages
open ReturnCapacity (sum distinct)
open Surety (Moment)
variable {K P I T A : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]

variable (resolve : A → I) (a : Case K P I T) (atTime : I → T) (unit : K)

def counted (i : I) (p : Part K P A) :=
  if (a.history.src i).file.market.currency = unit then
    share resolve i (dates a i (atTime i)) p else 0

def ceiling (w : Wire K P A) := if w.unit = unit then w.amount else 0

theorem once (p : Part K P A) (ids : List I) (unique : distinct ids) :
    sum (fun i => counted resolve a atTime unit i p) ids ≤ cost p := by
  have zero (i : I) (h : resolve p.alias ≠ i) : counted resolve a atTime unit i p = 0 := by
    simp [counted,share,portion,h]
  induction ids with
  | nil => exact Nat.zero_le _
  | cons i ids ih =>
    rw [sum]
    by_cases h : resolve p.alias = i
    · have nil : sum (fun j => counted resolve a atTime unit j p) ids = 0 := by
        have no := unique.1
        clear unique ih
        induction ids with
        | nil => rfl
        | cons j js prev =>
          simp only [List.mem_cons,not_or] at no
          rw [sum,zero j (by rw [h]; exact no.1),prev no.2,Nat.zero_add]
      rw [nil,Nat.add_zero]
      unfold counted share portion
      split
      · split
        · rename_i yes
          rw [if_neg (by intro bad; have e := yes.2.2.2.symm.trans bad.2.2.2; contradiction)]
          exact Nat.le_refl _
        · split <;> simp
      · exact Nat.zero_le _
    · rw [zero i h,Nat.zero_add]
      exact ih unique.2

theorem exchange {X Y : Type} (xs : List X) (ys : List Y) (f : X → Y → Nat) :
    sum (fun x => sum (f x) ys) xs = sum (fun y => sum (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => exact ih.trans (Nat.zero_add _).symm
  | cons x xs ih =>
    simp only [sum,ih,ReturnCapacity.add]

theorem single (ids : List I) (unique : distinct ids) (w : Wire K P A)
    (limit : sum cost w.parts ≤ w.amount) (ok : w.parts.all (fits resolve a w) = true) :
    sum (fun p => sum (fun i => counted resolve a atTime unit i p) ids) w.parts ≤ ceiling unit w := by
  unfold ceiling
  split
  · exact Nat.le_trans (ReturnCapacity.sum_le _ _ _ (fun p _ => once _ _ _ _ p ids unique)) limit
  · rename_i other
    have z (p : Part K P A) (m : p ∈ w.parts) (i : I) : counted resolve a atTime unit i p = 0 := by
      have h := List.all_eq_true.mp ok p m
      simp only [fits,Bool.and_eq_true,beq_iff_eq] at h
      by_cases e : resolve p.alias = i
      · subst i
        have ne : (a.history.src (resolve p.alias)).file.market.currency ≠ unit := by
          intro eq
          exact other (h.1.1.1.2.symm.trans (h.1.1.1.1.2.trans eq))
        simp [counted,ne]
      · simp [counted,share,portion,e]
    have zero {X : Type} (xs : List X) (f : X → Nat) (all : ∀ x ∈ xs, f x = 0) : sum f xs = 0 := by
      induction xs with
      | nil => rfl
      | cons x xs ih => rw [sum,all x (.head _),ih (fun u m => all u (.tail _ m)),Nat.zero_add]
    exact Nat.le_of_eq (zero _ _ (fun p m => zero _ _ (fun i _ => z p m i)))

end Obligations.Audit.ActFunding
