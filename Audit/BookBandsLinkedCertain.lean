import Audit.BookBandsLinkedRange
namespace Obligations.Audit.BookBands
open Surety.Deadline

open Surety
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
  (t : Terms Id Party) (key : Id) (tr : Nat) (part : Component)
  (w : Window) (day : Nat) (m : Moment) (xs : List (Submission Id Party))

variable (u : Band) (certain : Bool) (i : Nat)
local notation "U" => protectedUnit t key tr part w day (some m)
local notation "S" => supports t key tr part w day (some m)
variable (f : Submission Id Party)
local notation "collect" => fun ys => gather t key tr part w day (some m) ys (MProd.mk empty empty)
local notation "detail" => protection t key tr part u w day xs (some m)

def ordinary (g : Submission Id Party) := ∃ r, g.procedure = .ordinary r

theorem firm_term (h : ordinary f) :
    accepts false (weight w day (some m) true f) → accepts true (weight w day (some m) true f) := by
  obtain ⟨r,e⟩ := h
  change accepts false (f.procedure.weight w f.filedOn day) → accepts true (f.procedure.weight w f.filedOn day)
  rw [e,Procedure.weight]
  split <;> cases r <;> simp [accepts]

theorem firm_cut (order : Nat) (stamp : f.withinDay = some order)
    (apart : (⟨f.filedOn,order⟩ : Moment) ≠ m) :
    accepts false (weight w day (some m) false f) → accepts true (weight w day (some m) false f) := by
  let ok := match f.procedure with
    | .ordinary r => r != .informalDemand
    | .paymentOrder h => h.properCivilApplication
  have eq : weight w day (some m) false f =
      (if !ok || decide (m.day < f.filedOn) then Weight.none else
        if f.filedOn < m.day then .confirmed else
          if order < m.withinDay then .confirmed else
            if order = m.withinDay then .needsAssessment else .none) := by
    rcases f with ⟨_,_,_,_,_,_,_,_,p,d⟩
    change d = some order at stamp
    subst d
    rfl
  rw [eq]
  split
  · simp [accepts]
  next h =>
    have le : f.filedOn ≤ m.day := by
      apply Nat.le_of_not_gt; intro lt; simp [show m.day < f.filedOn by omega] at h
    split
    · simp [accepts]
    next e =>
      split
      · simp [accepts]
      split
      · next same =>
        exfalso
        apply apart
        cases m
        simp only [Moment.mk.injEq] at *
        exact ⟨by omega,same⟩
      simp [accepts]

theorem fixed_share (active : m.day ≤ day) (plain : ∀ g ∈ xs, ordinary g)
    (order : Nat) (stamp : f.withinDay = some order)
    (apart : (⟨f.filedOn,order⟩ : Moment) ≠ m) :
    share t key tr part w day m xs u false f ≤ share t key tr part w day m xs u true f := by
  rw [share_count _ _ _ _ _ _ _ _ _ _ _ active,share_count _ _ _ _ _ _ _ _ _ _ _ active]
  apply mono_count
  rintro j _ ⟨hu,⟨a,b,c⟩,h⟩
  refine ⟨hu,⟨a,b,firm_cut w day m f order stamp apart c⟩,h.imp_right ?_⟩
  rintro ⟨g,mem,x,y,z⟩
  exact ⟨g,mem,x,y,firm_term w day m g (plain g mem) z⟩

end Obligations.Audit.BookBands
