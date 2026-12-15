import Audit.CreditMoneyTransitions

namespace Obligations.Audit.CreditMoneyDifference
open CreditMoneyRegistry CreditMoneyReplay CreditMoneySeries CreditMoneyVersions CreditMoneyTransitions
variable {P I : Type} [DecidableEq P] {keys : I → Discharge.Target String P}

def carry (d : Balance I) (y : Version keys) : Balance I :=
  fun i => min (due y.frame i) (d i + (y.frame.rows i).unused)

def fits : Balance I → List (Version keys) → Prop
  | _,[] => True
  | d,y::ys => (∀ i, d i ≤ before y.frame i) ∧ fits (carry d y) ys

theorem test (x y : Version keys) (b d : Balance I) (eq : ∀ i, b i + d i = due x.frame i) :
    enough x y b ↔ ∀ i, d i ≤ before y.frame i := by
  constructor
  · intro h i
    have := h i
    have a := eq i
    have z := link x y i
    omega
  intro h i
  have := h i
  have a := eq i
  have z := link x y i
  omega

theorem advanceDiff (x y : Version keys) (b d : Balance I) (eq : ∀ i, b i + d i = due x.frame i)
    (i : I) :
    next .whole x y b i + carry d y i = due y.frame i := by
  have e := eq i
  have z := link x y i
  obtain ⟨_,cap,cash⟩ := read y.frame i
  simp only [next,advance,adjusted,use,carry]
  omega

theorem criterion (x : Version keys) (b d : Balance I) (ys : List (Version keys))
    (eq : ∀ i, b i + d i = due x.frame i) :
    allowed .whole x b ys ↔ Ordered x ys ∧ fits d ys := by
  induction ys generalizing x b d with
  | nil => simp [allowed,Ordered,fits]
  | cons y ys ih =>
    rw [allowed,Ordered,fits]
    constructor
    · rintro ⟨clock,ok,_,tail⟩
      obtain ⟨dates,rest⟩ := (ih _ _ _ (advanceDiff x y b d eq)).mp tail
      exact ⟨⟨clock,dates⟩,(test x y b d eq).mp ok,rest⟩
    rintro ⟨⟨clock,dates⟩,le,rest⟩
    have ok := (test x y b d eq).mpr le
    exact ⟨clock,ok,fun h => by contradiction,
      (ih _ _ _ (advanceDiff x y b d eq)).mpr ⟨dates,rest⟩⟩

theorem whole (x : Version keys) (ys : List (Version keys)) :
    (∃ v, joint .whole x (due x.frame) ys v) ↔ Ordered x ys ∧ fits (fun _ => 0) ys := by
  rw [exists_iff,criterion x _ (fun _ => 0) ys (fun i => Nat.add_zero _)]

end Obligations.Audit.CreditMoneyDifference
