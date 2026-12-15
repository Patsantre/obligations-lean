import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleWhole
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

abbrev Mask := List Bool

def masks : Nat → List Mask
  | 0 => [[]]
  | n+1 =>
    let ms := masks n
    ms.map (List.cons false) ++ ms.map (List.cons true)

theorem masks_exact (n : Nat) (m : Mask) : m ∈ masks n ↔ m.length = n := by
  induction n generalizing m with
  | zero => cases m <;> simp [masks]
  | succ n ih =>
    rw [masks,inUnion]
    cases m with
    | nil => simp [List.mem_map]
    | cons b bs => cases b <;> simp [List.mem_map,ih]

def uses (m : Mask) (i : Nat) := m.get? i = some true
instance (m : Mask) (i : Nat) : Decidable (uses m i) := by unfold uses; infer_instance

def subset (a b : Mask) := a.length = b.length ∧ ∀ i, uses a i → uses b i

def sub : Mask → Mask → Bool
  | [], [] => true
  | x :: xs, y :: ys => (!x || y) && sub xs ys
  | _, _ => false

theorem sub_exact (a b : Mask) : sub a b = true ↔ subset a b := by
  induction a generalizing b with
  | nil => cases b <;> simp [sub,subset,uses]
  | cons x xs ih =>
    cases b with
    | nil => simp [sub,subset]
    | cons y ys =>
      rw [sub,Bool.and_eq_true,ih]
      have h : (!x || y) = true ↔ (x = true → y = true) := by cases x <;> cases y <;> simp
      rw [h]
      constructor
      · rintro ⟨k,e,m⟩
        refine ⟨by simp [e],?_⟩
        intro i
        cases i with
        | zero => simpa [uses] using k
        | succ i => exact m i
      rintro ⟨e,m⟩
      exact ⟨by simpa [uses] using m 0,by simpa using e,fun i => m (i+1)⟩

theorem transitive (a b c : Mask) (u : subset a b) (v : subset b c) : subset a c :=
  ⟨u.1.trans v.1,fun i h => v.2 i (u.2 i h)⟩

def cost : Mask → Nat
  | [] => 0
  | x :: xs => cost xs + (if x then 1 else 0)

theorem strictCost (a b : Mask) (h : subset a b) : a = b ∨ cost a < cost b := by
  rw [← sub_exact] at h
  induction a generalizing b with
  | nil => cases b <;> simp [sub] at *
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      rw [sub,Bool.and_eq_true] at h
      have k := ih ys h.2
      cases x <;> cases y <;> simp [cost] at h ⊢
      all_goals rcases k with rfl|u <;> (try simp_all) <;> omega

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
