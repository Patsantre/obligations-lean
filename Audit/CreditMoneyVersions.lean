import Audit.CreditMoneyChanges
open Obligations
namespace Obligations.Audit.CreditMoneyVersions
open CreditMoneyChanges CreditMoneyReplay CreditMoneySeries CreditMoneyBook
open Discharge Surety BatchCounterBands ConfirmedCoverage PaymentCreditParts CoverageMultiplicity

variable {P I : Type} [DecidableEq P]
structure Version (keys : I → Target String P) where
  book : Book String P
  frame : Frame book keys

variable {keys : I → Target String P}

def prior (x : Version keys) (i : I) : State :=
  let c := (x.frame.rows i).history
  ⟨c.schedule.units,rest c x.frame.time x.frame.time⟩

def after (x : Version keys) (i : I) : State :=
  let c := (x.frame.rows i).history
  ⟨c.schedule.units,closed c x.frame.time x.frame.time⟩

theorem computed (x : Version keys) (i : I) :
    amount (after x i) = due x.frame i := by
  let c := (x.frame.rows i).history
  let t := x.frame.time
  have count := BookGrowth.count c.schedule.units (rest c t t) (closed c t t)
    (fun p m => (partitioned c t t p).mpr (.inl m))
  have eq : capacity c t = due x.frame i + selected c t := (read x.frame i).2.1
  unfold capacity selected at eq
  change c.schedule.units - net c.schedule.units (closed c t t) = _
  rw [count,← Nat.sub_sub,eq,Nat.add_sub_cancel]

def change (x y : Version keys) (i : I) :=
  diff (after x i) (prior y i) (slices (keys i) y.frame.posts)

theorem link (x y : Version keys) (i : I) :
    before y.frame i + (change x y i).fall = due x.frame i + (change x y i).rise := by
  rw [← computed]
  exact CreditMoneyChanges.balance (after x i) (prior y i) (slices (keys i) y.frame.posts)

def Ordered : Version keys → List (Version keys) → Prop
  | _,[] => True
  | x,y::ys => x.frame.time.before y.frame.time = true ∧ Ordered y ys

def enough (x y : Version keys) (b : Balance I) :=
  ∀ i, (change x y i).fall ≤ b i + (change x y i).rise

def adjusted (x y : Version keys) (b : Balance I) : Balance I :=
  fun i => b i + (change x y i).rise - (change x y i).fall

theorem bookLink (x y : Version keys) :
    enough x y (due x.frame) ∧ adjusted x y (due x.frame) = before y.frame := by
  constructor
  · intro i
    rw [← link]
    exact Nat.le_add_left ..
  funext i
  rw [adjusted,← link,Nat.add_sub_cancel]

theorem shortfall (x y : Version keys) (b : Balance I) :
    (∃ next : Balance I, ∀ i, next i + (change x y i).fall = b i + (change x y i).rise) ↔
      enough x y b := by
  constructor
  · rintro ⟨next,h⟩ i
    rw [← h i]
    exact Nat.le_add_left ..
  intro h
  exact ⟨adjusted x y b,fun i => Nat.sub_add_cancel (h i)⟩

end Obligations.Audit.CreditMoneyVersions
