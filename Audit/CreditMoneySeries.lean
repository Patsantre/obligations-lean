import Audit.CreditMoneyHistory

namespace Obligations.Audit.CreditMoneySeries
open CreditMoneyRegistry CreditMoneyReadings Consistency Composition
variable {I : Type}

structure Step (I : Type) where
  time : Surety.Moment
  selected : I → Nat
  cash : I → Nat

abbrev Balance (I : Type) := I → Nat
abbrev Report (I : Type) := I → Totals

def inputs (b : Balance I) (x : Step I) (s : Reading) : File I :=
  fun i => match s with
    | .designated => ⟨x.selected i,b i - x.selected i,x.cash i⟩
    | .whole => ⟨b i,0,x.cash i⟩

def ready (b : Balance I) (x : Step I) (s : Reading) :=
  s = .designated → ∀ i, x.selected i ≤ b i ∧ x.selected i ≤ x.cash i

def use (x : Step I) : Reading → Balance I
  | .designated => x.selected
  | .whole => x.cash

def advance (b : Balance I) (x : Step I) (s : Reading) : Balance I :=
  fun i => b i - use x s i

def line (b : Balance I) (x : Step I) (s : Reading) : Report I :=
  fun i => let used := min (use x s i) (b i)
           ⟨used,advance b x s i,x.cash i - used⟩

theorem one (b : Balance I) (x : Step I) (s : Reading) (ok : ready b x s) (v : Report I) :
    supports (inputs b x s) x.time s v ↔ v = line b x s := by
  have eq (i : I) : totals (answer (inputs b x s i) s) = line b x s i := by
    cases s with
    | designated =>
      have h := ok rfl i
      simp [inputs,totals,answer,roomFor,frozen,line,advance,use,CreditMoney.result]
      omega
    | whole =>
      simp [inputs,totals,answer,roomFor,frozen,line,advance,use,CreditMoney.result]
      omega
  rw [fixed]
  simp only [eq]
  exact ⟨fun h => (funext h).symm,fun e i => congrFun e.symm i⟩

def valid (s : Reading) : Balance I → List (Step I) → Prop
  | _,[] => True
  | b,x::xs => ready b x s ∧ valid s (advance b x s) xs

def trace (s : Reading) : Balance I → List (Step I) → List (Report I)
  | _,[] => []
  | b,x::xs => line b x s :: trace s (advance b x s) xs

def realizes (s : Reading) : Balance I → List (Step I) → List (Report I) → Prop
  | _,[],[] => True
  | b,x::xs,v::vs => supports (inputs b x s) x.time s v ∧
      realizes s (fun i => (v i).due) xs vs
  | _,_,_ => False

theorem exact (s : Reading) (b : Balance I) (xs : List (Step I)) (vs : List (Report I))
    (ok : valid s b xs) : realizes s b xs vs ↔ vs = trace s b xs := by
  induction xs generalizing b vs with
  | nil => cases vs <;> simp [realizes,trace]
  | cons x xs ih =>
    cases vs with
    | nil => simp [realizes,trace]
    | cons v vs =>
      rw [valid] at ok
      rw [realizes,one b x s ok.1,trace,List.cons.injEq]
      constructor
      · rintro ⟨rfl,h⟩
        exact ⟨rfl,(ih _ _ ok.2).mp h⟩
      rintro ⟨rfl,rfl⟩
      exact ⟨rfl,(ih _ _ ok.2).mpr rfl⟩

def closing (s : Reading) : Balance I → List (Step I) → Balance I
  | b,[] => b
  | b,x::xs => closing s (advance b x s) xs

def sum (f : A → Nat) : List A → Nat
  | [] => 0
  | x::xs => f x + sum f xs

private theorem addLine (b c d e f g j k : Nat) (le : c ≤ d) (eq : e = b - c)
    (h : f + g = e ∧ f + j = k) :
    min c b + f + g = b ∧ min c b + f + (d - min c b + j) = d + k := by omega

theorem conserved (s : Reading) (b : Balance I) (xs : List (Step I)) (vs : List (Report I))
    (ok : valid s b xs) (w : realizes s b xs vs) (i : I) :
    sum (fun v => (v i).credited) vs + closing s b xs i = b i ∧
    sum (fun v => (v i).credited) vs + sum (fun v => (v i).unused) vs =
      sum (fun x => x.cash i) xs := by
  rw [(exact s b xs vs ok).mp w]
  clear w
  induction xs generalizing b with
  | nil => simp [trace,sum,closing]
  | cons x xs ih =>
    rw [valid] at ok
    have h := ih _ ok.2
    have le : use x s i ≤ x.cash i := by
      cases s
      · exact (ok.1 rfl i).2
      · exact Nat.le_refl _
    simp only [trace,sum,line,closing]
    have e : advance b x s i = b i - use x s i := rfl
    exact addLine _ _ _ _ _ _ _ _ le e h

end Obligations.Audit.CreditMoneySeries
