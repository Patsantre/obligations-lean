import Audit.CreditMoneySeries

namespace Obligations.Audit.CreditMoneyReplay
open CreditMoneyRegistry CreditMoneyReadings CreditMoneyHistory CreditMoneySeries
open BatchCounterBands Discharge Surety
variable {P I : Type} [DecidableEq P]
variable {b : Book String P} {keys : I → Target String P}

structure Frame (b : Book String P) (keys : I → Target String P) where
  time : Moment
  posts : List (Posting P)
  law : BatchCounterCredit.law b time posts
  rows : I → Row b time posts
  same : ∀ i, (rows i).key = keys i

def step (x : Frame b keys) : Step I :=
  ⟨x.time,fun i => (file b x.time x.posts (x.rows i)).selected,fun i => (x.rows i).report.recorded⟩

def due (x : Frame b keys) : Balance I := fun i => (x.rows i).due
def before (x : Frame b keys) : Balance I :=
  fun i => CreditMoneyBook.capacity (x.rows i).history x.time

def report (x : Frame b keys) : Report I := fun i => recorded b x.time x.posts (x.rows i)

theorem read (x : Frame b keys) (i : I) :
    (step x).selected i = (x.rows i).report.credited ∧
    before x i = due x i + (step x).selected i ∧
    (step x).cash i = (step x).selected i + (x.rows i).unused := by
  let r := x.rows i
  obtain ⟨cap,sel,mass⟩ := CreditMoneyBook.observed b r.key x.time x.posts
    (CreditOperationReview.sound _ _ _ _ x.law) r.history r.report r.due r.unused
    r.hist r.assessed r.rem r.checked
  exact ⟨sel.symm,cap.symm.trans (congrArg (r.due + ·) sel),
    mass.symm.trans (congrArg (· + r.unused) sel)⟩

theorem onBook (x : Frame b keys) :
    ready (before x) (step x) .designated ∧
    advance (before x) (step x) .designated = due x ∧
    line (before x) (step x) .designated = report x := by
  refine ⟨fun _ i => ?_,?_,?_⟩
  · rw [(read x i).2.1,(read x i).2.2]
    exact ⟨Nat.le_add_left ..,Nat.le_add_right ..⟩
  · funext i
    simp [advance,use,(read x i).2.1]
  funext i
  obtain ⟨e,cap,mass⟩ := read x i
  simp only [line,advance,use,cap,mass,Nat.min_eq_left (Nat.le_add_left ..),
    Nat.add_sub_cancel,Nat.add_sub_cancel_left,e]
  rfl

def continuous : Moment → Balance I → List (Frame b keys) → Prop
  | _,_,[] => True
  | t,n,x::xs => t.before x.time = true ∧ n = before x ∧ continuous x.time (due x) xs

theorem replay (t : Moment) (n : Balance I) (xs : List (Frame b keys))
    (ok : continuous t n xs) :
    valid .designated n (xs.map step) ∧ trace .designated n (xs.map step) = xs.map report ∧
    valid .whole n (xs.map step) := by
  have whole (m : Balance I) (ys : List (Step I)) : valid .whole m ys := by
    induction ys generalizing m with
    | nil => trivial
    | cons y ys ih => exact ⟨fun h => by contradiction,ih _⟩
  refine ⟨?_,?_,whole ..⟩
  · induction xs generalizing t n with
    | nil => trivial
    | cons x xs ih =>
      rw [continuous] at ok
      rw [List.map,valid,ok.2.1,(onBook x).2.1]
      exact ⟨(onBook x).1,ih _ _ ok.2.2⟩
  induction xs generalizing t n with
  | nil => rfl
  | cons x xs ih =>
    rw [continuous] at ok
    rw [List.map,List.map,trace,ok.2.1,(onBook x).2.1,(onBook x).2.2,ih _ _ ok.2.2]

theorem singleReading (t : Moment) (n : Balance I) (xs : List (Frame b keys))
    (ok : continuous t n xs) (vs : List (Report I)) :
    (∃ s, realizes s n (xs.map step) vs) ↔
      vs = xs.map report ∨ vs = trace .whole n (xs.map step) := by
  obtain ⟨left,eq,right⟩ := replay t n xs ok
  rw [← eq,← CreditMoneySeries.exact _ _ _ _ left,← CreditMoneySeries.exact _ _ _ _ right]
  constructor
  · rintro ⟨s,w⟩
    cases s
    · exact .inl w
    · exact .inr w
  rintro (w|w)
  · exact ⟨.designated,w⟩
  · exact ⟨.whole,w⟩

end Obligations.Audit.CreditMoneyReplay
