import Audit.BookOrderCompactCheck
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

private theorem leastNat (p : Nat → Prop) (n : Nat) (ok : p n) :
    ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    by_cases earlier : ∃ j, j < n ∧ p j
    · obtain ⟨j,h,m⟩ := earlier
      exact ih j h m
    exact ⟨n,ok,fun j m => Nat.le_of_not_lt (fun h => earlier ⟨j,h,m⟩)⟩

theorem firstMoment (p : Moment → Prop) (someTime : ∃ t, p t) :
    ∃ t, p t ∧ ∀ u, p u → u.before t = false := by
  obtain ⟨⟨d,k⟩,ok⟩ := someTime
  obtain ⟨day,⟨j,h⟩,minD⟩ := leastNat (fun a => ∃ b, p ⟨a,b⟩) d ⟨k,ok⟩
  obtain ⟨step,m,minS⟩ := leastNat (fun b => p ⟨day,b⟩) j h
  refine ⟨⟨day,step⟩,m,?_⟩
  rintro ⟨a,b⟩ n
  have hd := minD a ⟨b,n⟩
  by_cases e : a = day
  · subst a
    have := minS b n
    simp [Moment.before]; omega
  simp [Moment.before,e]; omega

abbrev Dates := DebtId → Nat → Option Moment
def byTime (u : Option Moment) (t : Moment) := ∃ s, u = some s ∧ t.before s = false
def recorded (dates : Dates) : State := fun d t i => byTime (dates d i) t

theorem dated (dates : Dates) : increasing (recorded dates) := by
  rintro d t u i h ⟨s,e,m⟩
  exact ⟨s,e,transTime m h⟩

theorem dates_exist (a : State) (inc : increasing a) : ∃ dates, recorded dates = a := by
  have pick (d : DebtId) (i : Nat) : ∃ u, ∀ t, byTime u t ↔ a d t i := by
    by_cases yes : ∃ s, a d s i
    · obtain ⟨s,h,first⟩ := firstMoment _ yes
      refine ⟨some s,fun t => ⟨?_,fun m => ⟨s,rfl,first t m⟩⟩⟩
      rintro ⟨u,e,k⟩
      cases e
      exact inc _ _ _ _ k h
    exact ⟨none,fun t => iff_of_false (by rintro ⟨_,e,_⟩; contradiction) (fun m => yes ⟨t,m⟩)⟩
  exact ⟨fun d i => Classical.choose (pick d i),
    funext fun d => funext fun t => funext fun i => propext (Classical.choose_spec (pick d i) t)⟩

theorem dates_unique (a b : Dates) (eq : recorded a = recorded b) : a = b := by
  funext d i
  have h (t : Moment) : byTime (a d i) t ↔ byTime (b d i) t := by
    change recorded a d t i ↔ recorded b d t i
    rw [eq]
  generalize a d i = x at *
  generalize b d i = y at *
  cases x <;> cases y
  · rfl
  · rename_i s
    obtain ⟨_,e,_⟩ := (h s).mpr ⟨s,rfl,noLater _⟩
    contradiction
  · rename_i s
    obtain ⟨_,e,_⟩ := (h s).mp ⟨s,rfl,noLater _⟩
    contradiction
  rename_i s t
  obtain ⟨_,e,k⟩ := (h s).mp ⟨s,rfl,noLater _⟩
  obtain ⟨_,v,l⟩ := (h t).mpr ⟨t,rfl,noLater _⟩
  cases e; cases v
  cases s; cases t
  simp [Moment.before] at k l
  simp; omega

end History
end Obligations.Audit.FiniteConsistency
