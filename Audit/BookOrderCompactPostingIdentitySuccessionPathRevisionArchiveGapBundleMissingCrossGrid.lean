import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingCrossProjection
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
namespace Posting
open Refunds
namespace IdentityCheck
namespace Succession
namespace Path
namespace Revision
namespace Archive
namespace Gap
namespace Bundle
namespace Missing
namespace Cross


namespace RecordBook

def zero : Moment := ⟨0,0⟩

theorem floorTime (t : Moment) (xs : List Moment) :
    ∃ b ∈ zero :: xs, t.before b = false ∧ ∀ d ∈ xs, b.before d = t.before d := by
  induction xs with
  | nil => exact ⟨zero,.head _,by simp [zero,Moment.before],by simp⟩
  | cons a xs ih =>
    obtain ⟨b,h,u,m⟩ := ih
    by_cases large : t.before a = true
    · refine ⟨b,by simp at h ⊢; exact h.imp_right Or.inr,u,?_⟩
      intro d k
      rcases List.mem_cons.mp k with rfl|e
      · rw [large]; simp [Moment.before] at u large ⊢; omega
      exact m d e
    by_cases next : b.before a = true
    · refine ⟨a,.tail _ (.head _),Bool.eq_false_iff.mpr large,?_⟩
      intro d k
      rcases List.mem_cons.mp k with rfl|e
      · simp [Moment.before] at large ⊢; omega
      have p := m d e
      rw [Bool.eq_iff_iff] at p ⊢
      simp [Moment.before] at p next large ⊢
      omega
    refine ⟨b,by simp at h ⊢; exact h.imp_right Or.inr,u,?_⟩
    intro d k
    rcases List.mem_cons.mp k with rfl|e
    · exact (Bool.eq_false_iff.mpr next).trans (Bool.eq_false_iff.mpr large).symm
    exact m d e

theorem floorUnit (i : Nat) (xs : List Nat) :
    ∃ j ∈ 0 :: xs, j ≤ i ∧ ∀ d ∈ xs, (d ≤ j ↔ d ≤ i) := by
  obtain ⟨b,h,u,m⟩ := floorTime ⟨i,0⟩ (xs.map fun n => ⟨n,0⟩)
  refine ⟨b.day,?_,by simp [Moment.before] at u; omega,?_⟩
  · rcases List.mem_cons.mp h with rfl|h
    · exact .head _
    obtain ⟨n,k,rfl⟩ := List.mem_map.mp h
    exact .tail _ k
  intro d v
  have p := m _ (List.mem_map_of_mem (fun n => (⟨n,0⟩ : Moment)) v)
  rw [Bool.eq_iff_iff] at p
  simp [Moment.before] at p
  omega

variable {I : Type} (ed : I → Edition P) (ids : List I)

def dates := ids.bind fun i => (ed i).docs.map date
def edges := ids.bind fun i => (ed i).docs.bind fun d => [(scope d).lo,(scope d).hi]
def keys := ids.bind fun i => (obligations (ed i).book).map fun c => code c.target

def grid := (keys ed ids).bind fun k => (zero :: dates ed ids).bind fun t =>
  (0 :: edges ed ids).map fun i => Coordinate.mk k t i

end RecordBook

end Cross
end Missing
end Bundle
end Gap
end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
