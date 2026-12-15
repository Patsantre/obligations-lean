import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBound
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

def through : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: through n

theorem through_exact (n i : Nat) : i ∈ through n ↔ i ≤ n := by
  induction n with
  | zero => simp [through]
  | succ n ih => rw [through,List.mem_cons,ih]; omega

def lengths (n : Nat) : Option Nat → List Nat
  | none => through n
  | some k => [k]

def agrees (qty : Option Nat) (x : Portion) :=
  x.lo < x.hi ∧ (qty = none ∨ qty = some (x.hi - x.lo))

def ranges (n : Nat) (qty : Option Nat) :=
  (through n).bind fun i =>
    ((lengths (n-i) qty).filter fun k => decide (0 < k ∧ i+k ≤ n)).map
      fun k => Portion.mk i (i+k)

theorem ranges_exact (n : Nat) (qty : Option Nat) (x : Portion) :
    x ∈ ranges n qty ↔ agrees qty x ∧ x.hi ≤ n := by
  rw [ranges,Consistency.Composition.member_bind]
  constructor
  · rintro ⟨i,_,m⟩
    obtain ⟨k,u,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,e⟩ := List.mem_filter.mp u
    obtain ⟨pos,le⟩ := of_decide_eq_true e
    refine ⟨⟨Nat.lt_add_of_pos_right pos,?_⟩,le⟩
    cases qty with
    | none => exact .inl rfl
    | some q =>
      simp [lengths] at a
      simp [a]; omega
  rintro ⟨⟨pos,known⟩,le⟩
  refine ⟨x.lo,(through_exact ..).mpr (by omega),List.mem_map.mpr ⟨x.hi-x.lo,?_,?_⟩⟩
  · refine List.mem_filter.mpr ⟨?_,decide_eq_true (by omega)⟩
    rcases known with rfl|rfl
    · exact (through_exact ..).mpr (by omega)
    simp [lengths]
  rw [Nat.add_sub_of_le (Nat.le_of_lt pos)]

inductive Entry (P : Type) where
  | fixed (d : Deed P)
  | partialScope (template : Deed P) (quantity : Option Nat) (futureLimit : Option Nat := none)

variable (old new : Snapshot P)
def bound (d : Deed P) (future : Option Nat) :=
  if new.input.seen.before (date d) then future.getD 0 else ceiling old new d

def matchesEntry (new : Snapshot P) : Entry P → Deed P → Prop
  | .fixed d, y => d = y
  | .partialScope d qty future, y =>
    ∃ x, agrees qty x ∧ (new.input.seen.before (date d) = true → x.hi ≤ future.getD 0) ∧
      place x d = y

def options : Entry P → List (Deed P)
  | .fixed d => [d]
  | .partialScope d qty future => (ranges (bound old new d future) qty).map fun x => place x d

theorem options_exact (row : Entry P) (y : Deed P)
    (h : new.input.seen.before (date y) = false → (scope y).hi ≤ ceiling old new y) :
    y ∈ options old new row ↔ matchesEntry new row y := by
  cases row with
  | fixed => simp [options,matchesEntry,eq_comm]
  | partialScope d qty future =>
    rw [options,List.mem_map,matchesEntry]
    constructor
    · rintro ⟨x,k,rfl⟩
      obtain ⟨p,q⟩ := (ranges_exact ..).mp k
      exact ⟨x,p,fun t => by simpa [bound,t] using q,rfl⟩
    rintro ⟨x,k,m,rfl⟩
    refine ⟨x,(ranges_exact ..).mpr ⟨k,?_⟩,rfl⟩
    rw [bound]
    split
    · exact m (by assumption)
    next t =>
      obtain ⟨s,a,b⟩ := placed x d
      simp only [s,a,ceiling,b] at h
      exact h (Bool.eq_false_iff.mpr t)

end Gap
end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
