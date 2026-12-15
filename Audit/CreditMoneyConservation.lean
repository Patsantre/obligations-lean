import Audit.CreditMoneyTransitions

namespace Obligations.Audit.CreditMoneyConservation
open CreditMoneySeries CreditMoneyReplay CreditMoneyVersions CreditMoneyTransitions
open CreditMoneyRegistry (Reading)
variable {P I : Type} [DecidableEq P] {keys : I → Discharge.Target String P}

def increases (i : I) : Version keys → List (Version keys) → Nat
  | _,[] => 0
  | x,y::ys => (change x y i).rise + increases i y ys

def reductions (i : I) : Version keys → List (Version keys) → Nat
  | _,[] => 0
  | x,y::ys => (change x y i).fall + reductions i y ys

def lastDue (i : I) : Nat → List (Report I) → Nat
  | n,[] => n
  | _,v::vs => lastDue i (v i).due vs

theorem single (s : Reading) (b : Balance I) (x : Step I) (v : Report I)
    (ok : ready b x s) (h : CreditMoneyReadings.supports (inputs b x s) x.time s v) (i : I) :
    (v i).credited + (v i).due = b i ∧ (v i).credited + (v i).unused = x.cash i := by
  rw [(one _ _ _ ok _).mp h]
  have le : use x s i ≤ x.cash i := by
    cases s
    · exact (ok rfl i).2
    exact Nat.le_refl _
  simp only [line,advance]
  omega

private theorem combine (a b c d e f g h j k l m : Nat)
    (eq : a + b = c + d) (p : e + f = a ∧ e + g = h)
    (t : j + k + l = f + m) :
    (e + j) + (b + k) + l = c + (d + m) := by omega

theorem conserved (s : Reading) (x : Version keys) (b : Balance I)
    (ys : List (Version keys)) (vs : List (Report I)) (w : joint s x b ys vs) (i : I) :
    sum (fun v => (v i).credited) vs + reductions i x ys + lastDue i (b i) vs =
      b i + increases i x ys ∧
    sum (fun v => (v i).credited) vs + sum (fun v => (v i).unused) vs =
      sum (fun y => (step y.frame).cash i) ys := by
  induction ys generalizing x b vs with
  | nil =>
    cases vs
    · simp [sum,reductions,increases,lastDue]
    contradiction
  | cons y ys ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      rw [joint] at w
      obtain ⟨_,n,eq,ok,h,rest⟩ := w
      have p := single s n (step y.frame) v ok h i
      obtain ⟨debt,cash⟩ := ih y _ vs rest
      simp only [sum,reductions,increases,lastDue]
      exact ⟨combine _ _ _ _ _ _ _ _ _ _ _ _ (eq i) p debt,
        (Nat.add_add_add_comm ..).trans (by rw [p.2,cash])⟩

end Obligations.Audit.CreditMoneyConservation
