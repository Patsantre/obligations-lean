import Audit.BookOrderMixedInterAgainstPoolLiveSplitLots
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
inductive Destination (P : Type) where
  | owner (b : P)
  | extinguish (kind : Reason) (t : Moment) (id : String)

def distribute (w : Sheet P) (a : P) (take leave : Parts) (d : Destination P) : Sheet P :=
  let rest := (a,leave) :: others a w.lots
  match d with
  | .owner b => ⟨(b,take) :: rest,w.past⟩
  | .extinguish r t id => ⟨rest,record r t id take ++ w.past⟩

def move (w : Sheet P) (a : P) (n : Nat) (d : Destination P) :=
  let parts := splitAt (owned a w.lots) n
  distribute w a parts.1 parts.2 d

variable (w : Sheet P) (a : P) (n : Nat) (d : Destination P)

theorem measureMove (m : Parts → Nat) (zero : m [] = 0)
    (plus : ∀ x y, m (x ++ y) = m x + m y)
    (divide : ∀ xs, m (splitAt xs n).1 + m (splitAt xs n).2 = m xs) :
    m (allParts (move w a n d)) = m (allParts w) := by
  have p := partition a w.lots m zero plus
  have s := divide (owned a w.lots)
  cases d <;> simp only [move,distribute,allParts,flatten,List.map_append,recorded,plus] <;> omega

theorem preserves {face : Nat} (h : sound face w) : sound face (move w a n d) := by
  constructor
  · rw [measureMove w a n d size rfl sizeAppend _]
    · exact h.1
    intro xs
    obtain ⟨x,y⟩ := sizes xs n
    omega
  intro u
  rw [measureMove w a n d (hits u) rfl (hitsAppend u) (fun xs => splitHits xs n u)]
  exact h.2 u

def amount (a : P) (w : Sheet P) := size (owned a w.lots)

theorem shares (b : P) (diff : a ≠ b) :
    let y := move w a n (.owner b)
    amount a y = amount a w - n ∧
    amount b y = min (amount a w) n + amount b w ∧
    ∀ c, c ≠ a → c ≠ b → owned c y.lots = owned c w.lots := by
  simp only [move,amount,distribute,owned,ownOthers,diff,Ne.symm diff,if_false,if_true,
    List.append_nil,sizeAppend,(sizes _ n).1,(sizes _ n).2,true_and]
  intro c ca cb
  simp [ca,Ne.symm ca,Ne.symm cb]

theorem paid (kind : Reason) (t : Moment) (id : String) :
    let y := move w a n (.extinguish kind t id)
    amount a y = amount a w - n ∧
    size (y.past.map Mark.part) = min (amount a w) n + size (w.past.map Mark.part) ∧
    ∀ c, c ≠ a → owned c y.lots = owned c w.lots := by
  simp only [move,amount,distribute,owned,ownOthers,if_true,List.append_nil,
    List.map_append,recorded,sizeAppend,(sizes _ n).1,(sizes _ n).2,true_and]
  intro c ca
  simp [ca,Ne.symm ca]
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
