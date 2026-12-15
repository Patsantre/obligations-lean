import Audit.BookOrderMixedInterAgainstPoolAll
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
abbrev Parts := List Portion
def size : Parts → Nat
  | [] => 0
  | p :: ps => (p.hi-p.lo) + size ps

def hits (u : Nat) : Parts → Nat
  | [] => 0
  | p :: ps => (if p.has u then 1 else 0) + hits u ps

theorem hitsAppend (u : Nat) (xs ys : Parts) :
    hits u (xs ++ ys) = hits u xs + hits u ys := by
  induction xs with
  | nil => simp [hits]
  | cons p ps ih => simp [hits,ih,Nat.add_assoc]

def splitAt : Parts → Nat → Parts × Parts
  | [],_ => ([],[])
  | p :: ps,n =>
    if n = 0 then ([],p :: ps)
    else if n < p.hi-p.lo then ([⟨p.lo,p.lo+n⟩],⟨p.lo+n,p.hi⟩ :: ps)
    else let rest := splitAt ps (n-(p.hi-p.lo)); (p :: rest.1,rest.2)

theorem sizes (xs : Parts) (n : Nat) :
    size (splitAt xs n).1 = min (size xs) n ∧ size (splitAt xs n).2 = size xs - n := by
  induction xs generalizing n with
  | nil => simp [splitAt,size]
  | cons p ps ih =>
    rw [splitAt]
    have h := ih (n-(p.hi-p.lo))
    split
    · subst n; simp [size]
    split <;> simp only [size] <;> omega

theorem splitHits (xs : Parts) (n u : Nat) :
    hits u (splitAt xs n).1 + hits u (splitAt xs n).2 = hits u xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons p ps ih =>
    rw [splitAt]
    split
    · simp [hits]
    split
    · simp [hits,Portion.has]
      repeat' split <;> try omega
    have h := ih (n-(p.hi-p.lo))
    simp only [hits]; omega

def piece (i j : Nat) : Parts := if i < j then [⟨i,j⟩] else []
def exclude (x : Portion) : Parts → Parts
  | [] => []
  | p :: ps => piece p.lo (min p.hi x.lo) ++ piece (max p.lo x.hi) p.hi ++ exclude x ps

theorem pieceHits (i j u : Nat) : hits u (piece i j) = if i ≤ u ∧ u < j then 1 else 0 := by
  unfold piece
  split
  · simp [hits,Portion.has]
  simp [hits]; split <;> omega

theorem excludeHits (x : Portion) (ok : x.lo ≤ x.hi) (xs : Parts) (u : Nat) :
    hits u (exclude x xs) = if x.has u then 0 else hits u xs := by
  induction xs with
  | nil => simp [exclude,hits]
  | cons p ps ih =>
    simp only [exclude,hitsAppend,pieceHits,ih,hits,Portion.has,Bool.and_eq_true,decide_eq_true_eq]
    repeat' split <;> try omega
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
