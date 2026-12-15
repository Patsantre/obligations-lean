import Audit.BatchSetoffBands

namespace Obligations.Audit.BatchSetoffTrace
open Setoff BatchSetoffBands BatchPayments

structure Block where
  id : String
  day : Nat
  entries : List Match

def Block.amount (h : Block) := units h.id h.entries
def journal : List Block → List Match
  | [] => []
  | h::t => h.entries ++ journal t

def offset (cash : Nat → Nat) (face used day : Nat) := min face (used + cash day)

variable (cash : Nat → Nat) (active face : Nat)

def checked : Nat → Nat → List Block → Prop
  | _,_,[] => True
  | since,used,h::t =>
    since ≤ h.day ∧ h.id ∉ t.map Block.id ∧
    packed h.id used (offset cash face used h.day) active face h.entries = true ∧
    checked (h.day+1) (used+h.amount) t

theorem single (h : Block) (used : Nat) (ha : used ≤ active) (hp : used ≤ face)
    (ok : packed h.id used (offset cash face used h.day) active face h.entries = true) :
    used + h.amount ≤ active ∧ used + h.amount ≤ face ∧
    min (cash h.day) (face-used) = min (cash h.day) (face-(used+h.amount)) ∧
    (face-used-cash h.day) = h.amount + (face-(used+h.amount)-cash h.day) := by
  obtain ⟨x,y⟩ := bound _ _ _ _ _ _ ha (Nat.min_le_left ..) ok
  unfold Block.amount
  exact ⟨x,by omega,by omega,by omega⟩

theorem safe (mono : ∀ i j, i ≤ j → cash i ≤ cash j)
    (since used : Nat) (hs : List Block) (ha : used ≤ active) (hp : used ≤ face)
    (ok : checked cash active face since used hs) :
    used + sum Block.amount hs ≤ active ∧ used + sum Block.amount hs ≤ face ∧
    ∀ side u, Match.unitCount (journal hs) side u ≤ 1 ∧
      (Match.unitCount (journal hs) side u ≠ 0 →
        (if side then used else offset cash face used since) ≤ u ∧
        u < (if side then used + sum Block.amount hs else face)) := by
  induction hs generalizing since used with
  | nil => exact ⟨ha,hp,fun _ _ => ⟨(by decide : 0 ≤ 1),fun h => False.elim (h rfl)⟩⟩
  | cons h t ih =>
    obtain ⟨date,_,pack,tail⟩ := ok
    obtain ⟨a,p,_,_⟩ := single cash active face h used ha hp pack
    obtain ⟨one,two,rest⟩ := ih _ _ a p tail
    rw [sum,← Nat.add_assoc]
    refine ⟨one,two,?_⟩
    intro side u
    obtain ⟨le,range⟩ := rest side u
    have cap := (bound _ _ _ _ _ _ ha (Nat.min_le_left ..) pack).2
    have old := mono _ _ date
    have next := mono h.day (h.day+1) (Nat.le_succ _)
    rw [journal,BatchSetoffBands.append,coverage _ _ _ _ _ _ side u pack]
    unfold Block.amount at *
    cases side <;> simp only [Bool.false_eq_true,if_false,if_true,offset] at * <;>
      split <;> constructor <;> first | omega | (intro nz; constructor <;> omega)

theorem no_retroactive (mono : ∀ i j, i ≤ j → cash i ≤ cash j)
    (since used : Nat) (hs : List Block) (ha : used ≤ active) (hp : used ≤ face)
    (ok : checked cash active face since used hs) :
    min (cash since) (face-used) = min (cash since) (face-(used+sum Block.amount hs)) := by
  induction hs generalizing since used with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨date,_,pack,tail⟩ := ok
    obtain ⟨a,p,_keep,_⟩ := single cash active face h used ha hp pack
    have later := ih _ _ a p tail
    have old := mono _ _ date
    have next := mono h.day (h.day+1) (Nat.le_succ _)
    rw [sum,← Nat.add_assoc]
    omega
end Obligations.Audit.BatchSetoffTrace
