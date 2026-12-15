import Audit.CreditMoneyVersions

namespace Obligations.Audit.CreditMoneyTransitions
open CreditMoneyRegistry CreditMoneyReadings CreditMoneySeries CreditMoneyReplay CreditMoneyVersions
variable {P I : Type} [DecidableEq P] {keys : I → Discharge.Target String P}

def next (s : Reading) (x y : Version keys) (b : Balance I) :=
  advance (adjusted x y b) (step y.frame) s

def allowed (s : Reading) : Version keys → Balance I → List (Version keys) → Prop
  | _,_,[] => True
  | x,b,y::ys => x.frame.time.before y.frame.time = true ∧ enough x y b ∧
      ready (adjusted x y b) (step y.frame) s ∧ allowed s y (next s x y b) ys

def run (s : Reading) : Version keys → Balance I → List (Version keys) → List (Report I)
  | _,_,[] => []
  | x,b,y::ys => line (adjusted x y b) (step y.frame) s :: run s y (next s x y b) ys

def joint (s : Reading) :
    Version keys → Balance I → List (Version keys) → List (Report I) → Prop
  | _,_,[],[] => True
  | x,b,y::ys,v::vs =>
    x.frame.time.before y.frame.time = true ∧ ∃ n : Balance I,
      (∀ i, n i + (change x y i).fall = b i + (change x y i).rise) ∧
      ready n (step y.frame) s ∧
      supports (inputs n (step y.frame) s) y.frame.time s v ∧
      joint s y (fun i => (v i).due) ys vs
  | _,_,_,_ => False

theorem exact (s : Reading) (x : Version keys) (b : Balance I)
    (ys : List (Version keys)) (vs : List (Report I)) :
    joint s x b ys vs ↔ allowed s x b ys ∧ vs = run s x b ys := by
  induction ys generalizing x b vs with
  | nil => cases vs <;> simp [joint,allowed,run]
  | cons y ys ih =>
    cases vs with
    | nil => simp [joint,run]
    | cons v vs =>
      rw [joint,allowed,run,List.cons.injEq]
      constructor
      · rintro ⟨clock,n,eq,ok,h,w⟩
        have fits := (shortfall x y b).mp ⟨n,eq⟩
        have e : n = adjusted x y b := by
          funext i
          rw [adjusted,← eq i,Nat.add_sub_cancel]
        subst n
        have out := (one _ _ _ ok v).mp h
        subst v
        obtain ⟨valid,tail⟩ := (ih y (next s x y b) vs).mp w
        exact ⟨⟨clock,fits,ok,valid⟩,rfl,tail⟩
      rintro ⟨⟨clock,fits,ok,valid⟩,rfl,rfl⟩
      exact ⟨clock,adjusted x y b,fun i => Nat.sub_add_cancel (fits i),ok,
        (one _ _ _ ok _).mpr rfl,(ih y (next s x y b) _).mpr ⟨valid,rfl⟩⟩

theorem exists_iff (s : Reading) (x : Version keys) (b : Balance I) (ys : List (Version keys)) :
    (∃ vs, joint s x b ys vs) ↔ allowed s x b ys := by
  simp [exact]

def records (ys : List (Version keys)) := ys.map fun y => report y.frame

theorem designated (x : Version keys) (ys : List (Version keys)) (clock : Ordered x ys) :
    joint .designated x (due x.frame) ys (records ys) := by
  induction ys generalizing x with
  | nil => trivial
  | cons y ys ih =>
    rw [Ordered] at clock
    obtain ⟨ok,_,row⟩ := onBook y.frame
    change joint _ _ _ _ (report y.frame :: records ys)
    rw [joint]
    exact ⟨clock.1,before y.frame,link x y,ok,(one _ _ _ ok _).mpr row.symm,ih y clock.2⟩

theorem either (x : Version keys) (ys : List (Version keys)) (clock : Ordered x ys)
    (vs : List (Report I)) :
    (∃ s, joint s x (due x.frame) ys vs) ↔ vs = records ys ∨
      (allowed .whole x (due x.frame) ys ∧ vs = run .whole x (due x.frame) ys) := by
  have book := (exact ..).mp (designated x ys clock)
  constructor
  · rintro ⟨s,w⟩
    cases s
    · exact .inl (((exact ..).mp w).2.trans book.2.symm)
    · exact .inr ((exact ..).mp w)
  rintro (rfl|w)
  · exact ⟨.designated,designated x ys clock⟩
  · exact ⟨.whole,(exact ..).mpr w⟩

end Obligations.Audit.CreditMoneyTransitions
