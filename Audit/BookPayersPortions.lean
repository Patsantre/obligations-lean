import Audit.BookPayersDecision
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]

def paidBy (rs : List (Row K)) (who : Reimburser) :=
  sum (fun r => if r.payer = who then r.amount else 0) rs

def received (ps : List (Posting K)) (who : Reimburser) (k : K) :=
  sum (fun p => if p.row.payer = who then p.share k else 0) ps

theorem payment (r : Row K) (rs : List (Row K)) (w : Reimburser) :
    paidBy (r::rs) w = (if r.payer = w then r.amount else 0) + paidBy rs w := rfl

theorem receipt (r : Row K) (g : K → Nat) (ps : List (Posting K)) (w : Reimburser) (k : K) :
    received (⟨r,g⟩::ps) w k = (if r.payer = w then g k else 0) + received ps w k := rfl

theorem shares (is : List K) (ps : List (Posting K)) (rs : List (Row K))
    (h : accounts is rs ps) (w : Reimburser) :
    part is (paidBy rs w) (received ps w) := by
  obtain ⟨rfl,h⟩ := h
  induction ps with
  | nil => exact ⟨CapitalReview.zeros is _ (fun _ _ => rfl),fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨r,g⟩ := p
    have head := h _ (.head _)
    obtain ⟨eq,z⟩ := ih (fun a m => h _ (.tail _ m))
    constructor
    · rw [List.map_cons,payment]
      by_cases e : r.payer = w
      · have q : received (⟨r,g⟩::ps) w = fun k => g k + received ps w k :=
          funext (fun k => by rw [receipt,if_pos e])
        rw [q,add,eq,head.1,if_pos e]
      have q : received (⟨r,g⟩::ps) w = received ps w :=
        funext (fun k => by rw [receipt,if_neg e,Nat.zero_add])
      rw [q,eq,if_neg e,Nat.zero_add]
    intro k m
    have a : g k = 0 := head.2 k m
    simp [receipt,a,z k m]

end Obligations.Audit.BookPayers
