import Audit.BookOrderMixedInterAgainstPoolBatch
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
variable (b : Batch P) (c : Clock)
def insert (q : Request P) : List (Request P) → List (Request P)
  | [] => [q]
  | x :: xs => if (moment b q c).before (moment b x c) then q :: x :: xs else x :: insert q xs

def sort : List (Request P) → List (Request P)
  | [] => []
  | q :: qs => insert b c q (sort qs)

theorem memInsert (p q : Request P) (qs : List (Request P)) :
    p ∈ insert b c q qs ↔ p = q ∨ p ∈ qs := by
  induction qs with
  | nil => simp [insert]
  | cons x xs ih =>
    rw [insert]
    split <;> simp only [List.mem_cons,ih,or_left_comm]

theorem memSort (p : Request P) (qs : List (Request P)) :
    p ∈ sort b c qs ↔ p ∈ qs := by
  induction qs with
  | nil => rfl
  | cons x xs ih => rw [sort,memInsert,ih,List.mem_cons]

def ordered : List (Request P) → Bool
  | [] => true
  | x :: xs => xs.all (fun y => (moment b x c).before (moment b y c)) && ordered xs

def follows (r : Relation) : List (Request P) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, r (service (file b x),service (file b y)) = true) ∧ follows r xs

private theorem survives_dedup [BEq α] [LawfulBEq α] (x : α) (xs : List α) (mem : x ∈ xs) :
    x ∈ xs.eraseDups := by
  have reverseMem (ys : List α) (h : x ∈ ys) : x ∈ ys.reverse := by
    induction ys with
    | nil => cases h
    | cons y ys ih =>
      rw [List.reverse_cons]
      rcases List.mem_cons.mp h with rfl | tail
      · exact List.mem_append_of_mem_right _ (.head _)
      · exact List.mem_append_of_mem_left _ (ih tail)
  have loop (rest acc : List α) (h : x ∈ rest ∨ x ∈ acc) : x ∈ List.eraseDups.loop rest acc := by
    induction rest generalizing acc with
    | nil => exact reverseMem acc (by simpa using h)
    | cons y ys ih =>
      cases seen : acc.elem y <;> simp only [List.eraseDups.loop,seen]
      · apply ih
        simp only [List.mem_cons] at *
        rcases h with (hy | tail) | prior
        · exact .inr (.inl hy)
        · exact .inl tail
        · exact .inr (.inr prior)
      · apply ih
        rcases h with front | back
        · rcases List.mem_cons.mp front with rfl | tail
          · exact .inr (List.mem_of_elem_eq_true seen)
          · exact .inl tail
        · exact .inr back
  exact loop xs [] (.inl mem)

theorem serviceKey (q : Request P) (m : q ∈ b.requests) :
    service (file b q) ∈ events b := by
  unfold events
  have h : service (file b q) ∈ b.requests.bind (fun x => keys (file b x)) :=
    (Composition.member_bind ..).mpr ⟨q,m,.head _⟩
  exact survives_dedup _ _ h

theorem ordered_exact {r : Relation} (hr : chronological r) (qs : List (Request P))
    (sub : ∀ q ∈ qs, q ∈ b.requests) :
    ordered b (stamp (events b) r) qs = true ↔ follows b r qs := by
  induction qs with
  | nil => simp [ordered,follows]
  | cons x xs ih =>
    rw [ordered,Bool.and_eq_true,follows,ih (fun q m => sub q (.tail _ m)),List.all_eq_true]
    apply and_congr_left
    intro _
    apply forall_congr'
    intro y
    apply forall_congr'
    intro m
    rw [moment,moment,reflects hr _ _ _ (serviceKey b x (sub x (.head _))) (serviceKey b y (sub y (.tail _ m)))]
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
