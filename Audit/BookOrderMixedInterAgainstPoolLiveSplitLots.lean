import Audit.BookOrderMixedInterAgainstPoolLiveCursor
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Against
namespace Pool
namespace Live
open Subsidiary (Portion)
namespace Split
abbrev Lots (P : Type) := List (P × Parts)

def owned (a : P) : Lots P → Parts
  | [] => []
  | (b,ps) :: xs => if b = a then ps ++ owned a xs else owned a xs

def others (a : P) : Lots P → Lots P
  | [] => []
  | (b,ps) :: xs => if b = a then others a xs else (b,ps) :: others a xs

def flatten : Lots P → Parts
  | [] => []
  | (_,ps) :: xs => ps ++ flatten xs

theorem sizeAppend (ps qs : Parts) : size (ps ++ qs) = size ps + size qs := by
  induction ps with
  | nil => simp [size]
  | cons p ps ih => simp [size,ih,Nat.add_assoc]

theorem ownOthers (a b : P) (xs : Lots P) :
    owned b (others a xs) = if b = a then [] else owned b xs := by
  induction xs with
  | nil => simp [others,owned]
  | cons x xs ih =>
    obtain ⟨k,ps⟩ := x
    by_cases h : k = a
    · subst k
      by_cases m : b = a
      · subst b; simp [others,ih]
      simp [others,owned,ih,m,Ne.symm m]
    by_cases m : b = a
    · subst b; simp [others,owned,ih,h]
    simp [others,owned,ih,h,m]

theorem partition (a : P) (xs : Lots P) (measure : Parts → Nat)
    (zero : measure [] = 0) (plus : ∀ x y, measure (x ++ y) = measure x + measure y) :
    measure (owned a xs) + measure (flatten (others a xs)) = measure (flatten xs) := by
  induction xs with
  | nil => simp [owned,others,flatten,zero]
  | cons x xs ih =>
    obtain ⟨k,ps⟩ := x
    by_cases h : k = a <;> simp [owned,others,flatten,h,plus] <;> omega

structure Sheet (P : Type) where
  lots : Lots P
  past : List Mark

def allParts (w : Sheet P) := flatten w.lots ++ w.past.map Mark.part

def sound (face : Nat) (w : Sheet P) :=
  size (allParts w) = face ∧ ∀ u, hits u (allParts w) = if u < face then 1 else 0

def fromCursor (old : P) {n : Nat} (z : Cursor P n) : Sheet P :=
  ⟨[(z.state.account.holder,z.stock.held),(old,z.stock.kept)],z.stock.spent⟩

theorem inherited (old : P) {n : Nat} (z : Cursor P n) (h : valid z) :
    sound n (fromCursor old z) := by
  have unit := h.2
  simp only [sound,allParts,fromCursor,flatten,List.append_nil,sizeAppend,hitsAppend]
  constructor
  · have total : size (spent z.stock) =
        marked .cash z.stock + marked .offset z.stock + marked .identity z.stock := by
      unfold spent marked
      induction z.stock.spent with
      | nil => rfl
      | cons x xs ih => cases x with
        | mk kind t id p => cases kind <;> simp [size] at ih ⊢ <;> omega
    have := balance z h
    unfold spent at total
    omega
  exact unit
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
