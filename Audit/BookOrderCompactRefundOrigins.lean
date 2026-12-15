import Audit.BookOrderCompactRefundCredit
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

variable (rs : List Refund) (a : State) (d : DebtId) (i : Nat)
def begins (s : Moment) := a d s i ∧ ∀ u, carries rs d i u s → a d u i → u = s
def live (s t : Moment) := begins rs a d i s ∧ carries rs d i s t

theorem carryPrefix {s u t : Moment} (h : carries rs d i s t)
    (lo : u.before s = false) (hi : t.before u = false) : carries rs d i s u := by
  refine ⟨lo,?_⟩
  intro x m b n
  have := h.2 x m b n
  simp [Moment.before] at this hi ⊢
  omega

theorem antisymTime {s t : Moment} (h : t.before s = false) (k : s.before t = false) : s = t := by
  cases s; cases t
  simp [Moment.before] at *
  omega

theorem startExists (t : Moment) (h : a d t i) : ∃ s, live rs a d i s t := by
  obtain ⟨s,⟨paid,active⟩,first⟩ :=
    firstMoment (fun s => a d s i ∧ carries rs d i s t) ⟨t,h,refl ..⟩
  exact ⟨s,⟨paid,fun u k m => antisymTime k.1 (first u ⟨m,trans rs k active⟩)⟩,active⟩

theorem uniqueStart {s u t : Moment} (h : live rs a d i s t) (k : live rs a d i u t) : s = u := by
  by_cases e : u.before s = false
  · exact k.1.2 s (carryPrefix rs d i h.2 e k.2.1) h.1.1
  have g : s.before u = false := by simp [Moment.before] at e ⊢; omega
  exact (h.1.2 u (carryPrefix rs d i k.2 g h.2.1) k.1.1).symm

theorem debit_required (run : continues rs a) (s t : Moment)
    (order : t.before s = false) (yes : a d s i) (no : ¬ a d t i) :
    ∃ x ∈ rs, hits x d i ∧ s.before x.stop = true ∧ t.before x.stop = false := by
  apply Classical.byContradiction
  intro h
  apply no
  refine run d i s t ⟨order,?_⟩ yes
  intro x m b k
  cases e : t.before x.stop with
  | true => rfl
  | false => exact False.elim (h ⟨x,m,b,k,e⟩)

theorem newStart (proof : applies rs a) (x : Refund) (m : x ∈ rs) (hit : hits x d i)
    {s t : Moment} (k : live rs a d i s t) (after : t.before x.stop = false) :
    x.stop.before s = true := by
  have ne : s ≠ x.stop := by
    intro e
    have h := k.1.1
    rw [e,← hit.1] at h
    exact (proof x m i ⟨rfl,hit.2⟩).2 h
  have bound : s.before x.stop = false := by
    cases h : s.before x.stop with
    | false => rfl
    | true => have := k.2.2 x m hit h; simp [this] at after
  have neq := fun (t : Moment) (e : s ≠ t) (b : s.before t = false) => show t.before s = true from by
    cases c : t.before s with
    | true => rfl
    | false => exact False.elim (e (antisymTime c b))
  exact neq _ ne bound

end Refunds
end History
end Obligations.Audit.FiniteConsistency
