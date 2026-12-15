import Audit.BookOrderCompactEquations
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History

abbrev State := DebtId → Moment → Nat → Prop
def increasing (a : State) :=
  ∀ d t u i, Moment.before u t = false → a d t i → a d u i

def noLater (t : Moment) : t.before t = false := by simp [Moment.before]
theorem transTime {s t u : Moment} (a : t.before s = false) (b : u.before t = false) :
    u.before s = false := by
  simp [Moment.before] at *
  omega

variable (watch : Q → Entry J) (f : J → Amounts)
def seen (q : Q) (i : Nat) := (watch q).part.lo ≤ i ∧ i < (watch q).part.hi
def paid (q : Q) (i : Nat) :=
  f (watch q).file (watch q).debt (watch q).time ⟨i,i+1⟩ = 1

def matchesState (a : State) := ∀ q i, seen watch q i →
  (a (watch q).debt (watch q).time i ↔ paid watch f q i)

def respects (q r : Q) :=
  (watch q).debt = (watch r).debt → (watch r).time.before (watch q).time = false →
  ∀ i, seen watch q i → seen watch r i → paid watch f q i → paid watch f r i

def lower : State := fun d t i => ∃ q, (watch q).debt = d ∧ t.before (watch q).time = false ∧
  seen watch q i ∧ paid watch f q i

def upper : State := fun d t i => ∀ r, (watch r).debt = d → (watch r).time.before t = false →
  seen watch r i → paid watch f r i

theorem lowerInc : increasing (lower watch f) := by
  rintro d t u i k ⟨q,e,h,x⟩
  exact ⟨q,e,transTime h k,x⟩

theorem upperInc : increasing (upper watch f) := by
  intro d t u i k h r e g
  exact h r e (transTime k g)

theorem sandwich (a : State) (inc : increasing a) (ok : matchesState watch f a)
    (d : DebtId) (t : Moment) (i : Nat) :
    (lower watch f d t i → a d t i) ∧ (a d t i → upper watch f d t i) := by
  constructor
  · rintro ⟨q,rfl,k,m,p⟩
    exact inc _ _ _ _ k ((ok q i m).mpr p)
  rintro h r e k m
  rw [← e] at h
  exact (ok r i m).mp (inc _ _ _ _ k h)

theorem extremal (h : ∀ q r, respects watch f q r) :
    matchesState watch f (lower watch f) ∧ matchesState watch f (upper watch f) := by
  constructor
  · intro r i k
    constructor
    · rintro ⟨q,e,t,m,p⟩
      exact h q r e t i m k p
    exact fun p => ⟨r,rfl,noLater _,k,p⟩
  intro q i m
  exact ⟨fun p => p q rfl (noLater _) m,fun p r e t k => h q r e.symm t i m k p⟩

theorem common_iff :
    (∃ a, increasing a ∧ matchesState watch f a) ↔ ∀ q r, respects watch f q r := by
  constructor
  · rintro ⟨a,inc,ok⟩ q r e k i m n p
    have x := (ok q i m).mpr p
    rw [e] at x
    exact (ok r i n).mp (inc _ _ _ _ k x)
  exact fun h => ⟨_,lowerInc watch f,(extremal watch f h).1⟩

end History
end Obligations.Audit.FiniteConsistency
