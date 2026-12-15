import Audit.BookRefundBank
namespace Obligations.Audit.BookRefund
open BookUndue BookApportion
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def unused (a : Amounts) : List Wire → Nat
  | [] => 0
  | w::ws => (w.units - a w.id) + unused a ws

theorem account (ws : List Wire) (a : Amounts)
    (h : ∀ w ∈ ws, a w.id ≤ w.units) :
    sum a (numbers ws) + unused a ws = funds ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have ok := h w (.head _)
    have e := ih (fun j m => h j (.tail _ m))
    change a w.id + sum a (numbers ws) + (w.units - a w.id + unused a ws) = w.units + funds ws
    omega

theorem complete (ws : List Wire) (a : Amounts)
    (h : ∀ w ∈ ws, a w.id ≤ w.units) :
    unused a ws = 0 ↔ ∀ w ∈ ws, a w.id = w.units := by
  induction ws with
  | nil => simp [unused]
  | cons w ws ih =>
    have le := h w (.head _)
    have eq := ih (fun j m => h j (.tail _ m))
    rw [unused]
    constructor
    · intro e j m
      cases m with
      | head => omega
      | tail _ t => exact eq.mp (by omega) _ t
    intro each
    rw [each _ (.head _),eq.mpr (fun j m => each _ (.tail _ m))]
    omega

variable (cut seen : Moment) (os : Sources) (cs : List Case) (ws : List Wire)

theorem combined (ok : backed cut seen os cs ws) :
    total (entries cut cs) + outstanding cs = portions cs ∧
    total (entries cut cs) + unused (usage (entries cut cs)) ws = funds ws ∧
    portions cs + unused (usage (entries cut cs)) ws = funds ws + outstanding cs := by
  have first := books cut seen os cs (fun d m => (ok.2.2.1 _ m).1)
  have last := account ws (usage (entries cut cs)) (fun w m => (ok.2.2.2 _ m).2)
  rw [itemized _ _ ok.2.1 (referenced _ _ _ _ _ ok)] at last
  exact ⟨first,last,by omega⟩

theorem fully_used (ok : backed cut seen os cs ws) :
    outstanding cs + funds ws = portions cs ↔
      ∀ w ∈ ws, usage (entries cut cs) w.id = w.units := by
  have eq := (combined _ _ _ _ _ ok).2.2
  rw [← complete _ _ (fun w m => (ok.2.2.2 _ m).2)]
  omega

theorem shortage (bad : funds ws + outstanding cs < portions cs) :
    audit cut seen os cs ws = false := by
  rw [← Bool.not_eq_true,audit_exact]
  intro ok
  have eq := (combined _ _ _ _ _ ok).2.2
  omega

theorem local_funding (ok : backed cut seen os cs ws) (w : Wire) (m : w ∈ ws) :
    usage (entries cut cs) w.id + (w.units - usage (entries cut cs) w.id) = w.units ∧
      w.id ∉ ids cs := by
  obtain ⟨diff,le⟩ := ok.2.2.2 w m
  exact ⟨by omega,diff⟩

end Obligations.Audit.BookRefund
