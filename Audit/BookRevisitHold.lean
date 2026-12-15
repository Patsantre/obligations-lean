import Audit.BookRevisitMargin
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract completes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (old new : List (Row K))
variable (lock : K → Bool) (ps qs : List (Posting K))

def keep (f : K → Nat) := fun i => if lock i then f i else 0
def loose (f : K → Nat) := fun i => if lock i then 0 else f i

def preserves := ∀ i, lock i = true → extract i ps = extract i qs

def capacity (t : Moment) := loose lock (cap ls new t)

def residue (ks : List K) (p : Posting K) : Row K :=
  {p.row with amount := sum (loose lock p.share) ks}

theorem partition (ks : List K) (f : K → Nat) :
    sum (keep lock f) ks + sum (loose lock f) ks = sum f ks := by
  rw [←add]
  apply sum_eq
  intro i _
  simp [keep,loose];split <;> omega

theorem retained (h : preserves lock ps qs) (t : Moment) :
    keep lock (used ps t) = keep lock (used qs t) := by
  funext k
  cases e : lock k with
  | false => simp [keep,e]
  | true =>
    simp only [keep,e,if_true,←BookPayers.reading,h k e]

theorem monotone_capacity : Monotone (capacity ls new lock) := by
  intro a b past k
  cases e : lock k <;> simp [capacity,loose,e,mono ls new _ _ past k]

theorem left_total (ks : List K) (t : Moment) :
    amount (ps.map (residue lock ks)) t = sum (loose lock (used ps t)) ks := by
  induction ps with
  | nil => exact (CapitalReview.zeros ks _ (fun i _ => by simp [loose,used])).symm
  | cons p ps ih =>
    cases e : t.before p.row.atTime with
    | true =>
      have z : used (p::ps) t = used ps t := funext fun k => by simp [used,e]
      rw [z,←ih]
      simp [amount,residue,e]
    | false =>
      have z : loose lock (used (p::ps) t) =
          fun k => loose lock p.share k + loose lock (used ps t) k := by
        funext k
        cases h : lock k <;> simp [used,e,loose,h]
      rw [z,add,←ih]
      simp [amount,residue,e]

theorem ordered_left (ks : List K) (ord : Ordered (ps.map Posting.row)) :
    Ordered (ps.map (residue lock ks)) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    rw [List.map_cons,Ordered] at ord ⊢
    refine ⟨?_,ih ord.2⟩
    intro a m
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp m
    exact ord.1 b.row (List.mem_map_of_mem Posting.row mb)

end Obligations.Audit.BookRevisit
