import Audit.BookOrderCompactOnce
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
namespace Refunds

structure Refund where
  debt : DebtId
  part : Portion
  start : Moment
  stop : Moment
  deriving DecidableEq

def hits (x : Refund) (d : DebtId) (i : Nat) :=
  x.debt = d ∧ x.part.lo ≤ i ∧ i < x.part.hi

variable (rs : List Refund)
def carries (d : DebtId) (i : Nat) (s t : Moment) :=
  t.before s = false ∧ ∀ x ∈ rs, hits x d i → s.before x.stop = true → t.before x.stop = true

theorem refl (d : DebtId) (i : Nat) (t : Moment) : carries rs d i t t :=
  ⟨noLater _,fun _ _ _ h => h⟩

theorem trans {d : DebtId} {i : Nat} {s t u : Moment}
    (a : carries rs d i s t) (b : carries rs d i t u) : carries rs d i s u :=
  ⟨transTime a.1 b.1,fun x h m k => b.2 x h m (a.2 x h m k)⟩

def continues (a : State) :=
  ∀ d i s t, carries rs d i s t → a d s i → a d t i

def applies (a : State) :=
  ∀ x ∈ rs, ∀ i, hits x x.debt i → a x.debt x.start i ∧ ¬a x.debt x.stop i

def validPair (x y : Refund) :=
  x.debt = y.debt → max x.part.lo y.part.lo < min x.part.hi y.part.hi →
    x = y ∨ x.stop.before y.start = true ∨ y.stop.before x.start = true

def sound := ∀ x ∈ rs, (x.part.lo < x.part.hi ∧ x.start.before x.stop = true) ∧
  ∀ y ∈ rs, validPair x y

theorem untilStop (ok : sound rs) (x : Refund) (m : x ∈ rs) (i : Nat)
    (hit : hits x x.debt i) (t : Moment) (lo : t.before x.start = false)
    (hi : t.before x.stop = true) : carries rs x.debt i x.start t := by
  refine ⟨lo,?_⟩
  intro y n h k
  obtain ⟨e,l,u⟩ := h
  obtain ⟨_,a,b⟩ := hit
  rcases (ok x m).2 y n e.symm (by omega) with rfl|p|p
  · exact hi
  · have j := (ok y n).1.2
    simp [Moment.before] at *
    omega
  simp [Moment.before] at *
  omega

theorem returned (ok : sound rs) (a : State) (run : continues rs a) (proof : applies rs a)
    (x : Refund) (m : x ∈ rs) (i : Nat) (hit : hits x x.debt i)
    (t : Moment) (lo : t.before x.start = false) (hi : x.stop.before t = false) :
    a x.debt t i ↔ t.before x.stop = true := by
  constructor
  · intro paidAt
    by_cases e : t = x.stop
    · subst t
      exact False.elim ((proof x m i hit).2 paidAt)
    have aux (u v : Moment) (h : v.before u = false) (ne : u ≠ v) : u.before v = true := by
      cases u; cases v
      simp [Moment.before] at h ne ⊢
      omega
    exact aux _ _ hi e
  exact fun k => run _ _ _ _ (untilStop rs ok x m i hit t lo k) (proof x m i hit).1

end Refunds
end History
end Obligations.Audit.FiniteConsistency
