import Audit.CreditMoneyLifeSeries

namespace Obligations.Audit.CreditMoneyLifeBridge
open CreditMoneyCatalog CreditMoneyScan CreditMoneyComplete CreditMoneyLife
open CreditMoneyVersions CreditMoneyReplay
open CreditMoneyRegistry (Reading)
open CreditMoneySeries (Report)
open CreditMoneyLifeSeries (run)
variable {P I : Type} [DecidableEq P] {ks : I → Key P}

def focus (x : Version ks) (i : I) : Single (ks i) :=
  single (raw x) (ks i) ⟨x.frame.rows i,x.frame.same i⟩

theorem read (s : Reading) (x : Version ks) (i : I) (t : Option Surety.Moment) (p : State (ks i)) :
    CreditMoneyLifeStep.advance s t p (raw x) =
      CreditMoneyLifeStep.present s t p (focus x i) := by
  let e : Entry (raw x) (ks i) := ⟨x.frame.rows i,x.frame.same i⟩
  have mem := found (raw x) e.val
  rw [e.property] at mem
  rw [CreditMoneyLifeStep.advance,if_pos mem,returns _ _ e]
  rfl

def stable : Version ks → List (Version ks) → Prop
  | _,[] => True
  | x,y::ys => (∀ i, opens (focus x i) = opens (focus y i)) ∧ stable y ys

def here (s : Reading) (x y : Version ks) (b : I → Nat) (i : I) :=
  (change x y i).fall ≤ b i + (change x y i).rise ∧
  (s = .designated → (step y.frame).selected i ≤ adjusted x y b i)

def localLine (s : Reading) (x y : Version ks) (b : I → Nat) (i : I) :=
  CreditMoneySeries.line (fun _ => adjusted x y b i) (step (focus y i).frame) s

theorem one (s : Reading) (x y : Version ks) (b : I → Nat) (i : I)
    (r : Report Unit) (eq : (r ()).due = b i) (same : opens (focus x i) = opens (focus y i))
    (xs : List (Slice P)) :
    (run s (some x.frame.time) (.live (focus x i) r) (raw y :: xs)).isSome = true ↔
      here s x y b i ∧
      (run s (some y.frame.time) (.live (focus y i) (localLine s x y b i)) xs).isSome = true := by
  rw [run,read]
  have dec : available (.live (focus x i) r) (focus y i) =
      if (change x y i).fall ≤ b i + (change x y i).rise then some (adjusted x y b i) else none := by
    simp only [available,same,true_and,eq]
    rfl
  have test : readyAt s (focus y i) (adjusted x y b i) = true ↔
      (s = .designated → (step y.frame).selected i ≤ adjusted x y b i) := by
    cases s <;> simp [readyAt]
    rfl
  simp only [CreditMoneyLifeStep.present,CreditMoneyLifeStep.permits,if_true,dec,here]
  split
  · rename_i le
    cases h : readyAt s (focus y i) (adjusted x y b i) with
    | false =>
      have no := mt test.mpr (by simp [h])
      simp [applyMoney,h,no]
    | true =>
      simp only [Option.bind_some,Option.bind,applyMoney,h,if_true,le,test.mp h,true_and]
      change (do let tail ← run s (some y.frame.time)
                      (.live (focus y i) (localLine s x y b i)) xs
                 return State.live (focus y i) (localLine s x y b i) :: tail).isSome = true ↔ _
      cases run s (some y.frame.time) (.live (focus y i) (localLine s x y b i)) xs <;> simp [test.mp h]
      exact test.mp h
  rename_i bad
  simp [bad]

open CreditMoneyTransitions (joint allowed next exists_iff)

theorem series (s : Reading) (x : Version ks) (ys : List (Version ks))
    (ok : stable x ys) (b : I → Nat) (r : I → Report Unit) (eq : ∀ i, (r i ()).due = b i) :
    (Ordered x ys ∧ ∀ i, (run s (some x.frame.time) (.live (focus x i) (r i))
      (ys.map raw)).isSome = true) ↔ allowed s x b ys := by
  induction ys generalizing x b r with
  | nil => simp [Ordered,run,allowed]
  | cons y ys ih =>
    rw [stable] at ok
    have tail := ih y ok.2 (next s x y b) (localLine s x y b) (by intro i; cases s <;> rfl)
    rw [Ordered,allowed,List.map_cons,← tail]
    constructor
    · rintro ⟨⟨time,dates⟩,h⟩
      have each := fun i => (one s x y b i (r i) (eq i) (ok.1 i) _).mp (h i)
      exact ⟨time,fun i => (each i).1.1,fun e i =>
        ⟨(each i).1.2 e,((onBook y.frame).1 rfl i).2⟩,dates,fun i => (each i).2⟩
    rintro ⟨time,enough,ready,dates,h⟩
    exact ⟨⟨time,dates⟩,fun i => (one s x y b i (r i) (eq i) (ok.1 i) _).mpr
      ⟨⟨enough i,fun e => (ready e i).1⟩,h i⟩⟩

theorem firstRow (s : Reading) (x : Version ks) (ys : List (Version ks)) (i : I) :
    (run s none (State.waiting (k := ks i)) (raw x :: ys.map raw)).isSome = true ↔
      (run s (some x.frame.time) (.live (focus x i) (report (focus x i).frame))
        (ys.map raw)).isSome = true := by
  rw [run,read]
  simp only [CreditMoneyLifeStep.present]
  change (do let tail ← run s (some x.frame.time) (.live (focus x i) (report (focus x i).frame))
                (ys.map raw)
             return State.live (focus x i) (report (focus x i).frame) :: tail).isSome = true ↔ _
  cases run s (some x.frame.time) (.live (focus x i) (report (focus x i).frame))
    (ys.map raw) <;> rfl

theorem dates (x : Version ks) (ys : List (Version ks)) :
    CreditMoneyLifeSeries.chronological (some x.frame.time) (ys.map raw) = true ↔ Ordered x ys := by
  induction ys generalizing x with
  | nil => simp [Ordered,CreditMoneyLifeSeries.chronological]
  | cons y ys ih =>
    rw [List.map_cons,CreditMoneyLifeSeries.chronological,Bool.and_eq_true,Ordered,← ih y]
    rfl

theorem same (s : Reading) (x : Version ks) (ys : List (Version ks))
    (ok : stable x ys) (covers : ∀ k ∈ keys (raw x :: ys.map raw), ∃ i, ks i = k) :
    CreditMoneyLifeSeries.check s (raw x :: ys.map raw) = true ↔
      ∃ vs, joint s x (due x.frame) ys vs := by
  rw [exists_iff,← series s x ys ok (due x.frame) (fun i => report (focus x i).frame) (fun _ => rfl)]
  rw [CreditMoneyLifeSeries.check,Bool.and_eq_true,List.all_eq_true,
    CreditMoneyLifeSeries.chronological,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨_,clock⟩,h⟩
    refine ⟨(dates x ys).mp clock,fun i => (firstRow ..).mp (h _ ?_)⟩
    have m := found (raw x) (x.frame.rows i)
    rw [x.frame.same] at m
    exact (covered ..).mpr ⟨_,.head _,m⟩
  rintro ⟨clock,h⟩
  refine ⟨⟨rfl,(dates x ys).mpr clock⟩,?_⟩
  intro k m
  obtain ⟨i,rfl⟩ := covers _ m
  exact (firstRow ..).mpr (h i)

end Obligations.Audit.CreditMoneyLifeBridge
