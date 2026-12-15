import Audit.PriceSteps
import Audit.VisiblePayments

namespace Obligations.Audit.PriceObservations
open ClaimTransfer
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (c : Denominated P I) (cut : Moment) (g : Option GrantedPart)

abbrev Row (P I : Type) := Entry String (Posting String P I)

def atRow (r : Row P I) (x : PricePoint) : Prop :=
  match c.chain.atTime r.time with
  | .error _ => False
  | .ok st => x ∈ c.points g r.id r.time st.account

private theorem append (x : α) (a b : List α) : x ∈ a ++ b ↔ x ∈ a ∨ x ∈ b := by
  induction a <;> simp_all [or_assoc]

theorem rows (rs : List (Row P I)) (xs : List PricePoint)
    (ok : c.paymentPoints g rs = .ok xs) (x : PricePoint) :
    x ∈ xs ↔ ∃ r ∈ rs, atRow c g r x := by
  induction rs generalizing xs with
  | nil =>
    simp [Denominated.paymentPoints] at ok
    simp [← ok]
  | cons r rs ih =>
    cases h : c.chain.atTime r.time with
    | error => simp [Denominated.paymentPoints,h,bind,Except.bind] at ok
    | ok st =>
      cases e : c.paymentPoints g rs with
      | error => simp [Denominated.paymentPoints,h,e,bind,Except.bind] at ok
      | ok ys =>
        simp [Denominated.paymentPoints,h,e,bind,Except.bind,pure,Except.pure] at ok
        subst xs
        simp [append,ih ys e,atRow,h]

def cash (x : PricePoint) :=
  ∃ r ∈ c.chain.base.payments,
    VisiblePayments.visible c.chain.base.claim.id c.chain.base.opening cut
      c.chain.base.opensBeforeEntries r ∧ atRow c g r x

def transfer (x : PricePoint) :=
  g.isSome = true ∧ match c.chain.transfersAt cut with
  | .error _ => False
  | .ok stages => ∃ s ∈ stages, Stage.identityPoint s = x

theorem observations (xs : List PricePoint) (ok : c.observations cut g = .ok xs) (x : PricePoint) :
    x ∈ xs ↔ cash c cut g x ∨ transfer c cut g x := by
  cases h : c.chain.base.paymentRows cut with
  | error => simp [Denominated.observations,h,bind,Except.bind] at ok
  | ok rs =>
    cases e : c.paymentPoints g rs with
    | error => simp [Denominated.observations,h,e,bind,Except.bind] at ok
    | ok ys =>
      have mem : x ∈ ys ↔ cash c cut g x := by
        rw [rows c g rs ys e]
        unfold cash
        simp only [VisiblePayments.exact _ _ _ _ _ rs h,and_assoc]
      cases a : g.isSome with
      | false =>
        simp [Denominated.observations,h,e,a,bind,Except.bind,pure,Except.pure] at ok
        subst xs
        simp [mem,transfer,a]
      | true =>
        cases b : c.chain.transfersAt cut with
        | error => simp [Denominated.observations,h,e,a,b,bind,Except.bind,pure,Except.pure] at ok
        | ok ss =>
          simp [Denominated.observations,h,e,a,b,bind,Except.bind,pure,Except.pure] at ok
          subst xs
          simp [append,mem,transfer,a,b,List.mem_map]

theorem visible (x : PricePoint) (m : cash c cut g x ∨ transfer c cut g x) :
    PriceSteps.visible cut x := by
  rcases m with ⟨r,_,v,p⟩ | ⟨_,m⟩
  · right
    have eq : x.time = r.time := by
      unfold atRow at p
      split at p
      · contradiction
      unfold Denominated.points at p
      split at p <;> simp at p
      · subst x; rfl
      · rcases p with rfl | rfl <;> rfl
    exact eq.symm ▸ v.2.1
  · left
    split at m
    · contradiction
    obtain ⟨s,_,rfl⟩ := m
    rfl

end Obligations.Audit.PriceObservations
