import Audit.BookRevisionLink
import Audit.SystematicSecurity
namespace Obligations.Audit.BookPair
open IndependentGuarantee IndependentGuarantee.Cession
open Surety (Moment)
variable {K P A : Type}

inductive Ordered : List A → List A → Prop
  | done (ys) : Ordered [] ys
  | skip {xs ys y} : Ordered xs ys → Ordered xs (y::ys)
  | take {xs ys x} : Ordered xs ys → Ordered (x::xs) (x::ys)

theorem drop_first {x : A} {xs ys : List A} (h : Ordered (x::xs) ys) :
    Ordered xs ys := by
  induction ys with
  | nil => cases h
  | cons y ys ih =>
    cases h with
    | skip u => exact .skip (ih u)
    | take u => exact .skip u

def accepts [DecidableEq A] : List A → List A → Bool
  | [],_ => true
  | _::_,[] => false
  | x::xs,y::ys => if x = y then accepts xs ys else accepts (x::xs) ys

theorem exact_order [DecidableEq A] (xs ys : List A) :
    accepts xs ys = true ↔ Ordered xs ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs
    · exact iff_of_true rfl (.done [])
    exact ⟨by simp [accepts],fun h => by cases h⟩
  | cons y ys ih =>
    cases xs with
    | nil => exact iff_of_true rfl (.done _)
    | cons x xs =>
      by_cases eq : x = y
      · subst y
        rw [accepts,if_pos rfl,ih]
        constructor
        · exact fun u => .take u
        intro h
        cases h with
        | take u => exact u
        | skip u => exact drop_first u
      rw [accepts,if_neg eq,ih]
      constructor
      · exact fun u => .skip u
      intro h
      cases h with
      | skip u => exact u
      | take u => contradiction

theorem capacity {xs ys : List A} (h : Ordered xs ys) : xs.length ≤ ys.length := by
  induction h with
  | done => simp
  | skip _ ih => simp; omega
  | take _ ih => simpa

end Obligations.Audit.BookPair
