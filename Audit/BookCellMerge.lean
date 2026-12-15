import Audit.BookCellSearch
namespace Obligations.Audit.BookCell
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity BookApportion

def merge (ls : Schedule) (v : Tables) : Book → Allocation
  | [] => fun _ => 0
  | r::rs => fun k => if k = r.key then charge (ls r.body.pool).keys (v r.body.pool) r
      else merge ls v rs k

theorem lookup (ls : Schedule) (v : Tables) (xs : Book) (sep : Separate xs)
    (r : Line) (h : r ∈ xs) :
    merge ls v xs r.key = charge (ls r.body.pool).keys (v r.body.pool) r := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head => simp [merge]
    | tail _ m => simpa [merge,sep.1 r m] using ih sep.2 m

def live (xs : Book) (p : String) := ∃ r ∈ xs, r.body.pool = p

def guarded (p : String) (a : Policy) (ks : List String) (xs : Book) (m : Matrix) :=
  ∀ r ∈ xs, r.body.pool = p → ∀ j ∈ ks, a r.key j (m r.key j) = true

variable (ls : Schedule) (v : Tables) (xs : Book) (p : String) (a : Policy)
  (c : Amounts) (t : Nat)

theorem local_ok (sep : Separate xs)
    (h : plan p a (ls p).keys xs c t (v p)) :
    fits p (merge ls v xs) c (ls p).keys xs (v p) ∧
      guarded p a (ls p).keys xs (v p) ∧ total p (atKey (merge ls v xs)) xs = t := by
  have row (r) (mem : r ∈ xs) : charge (ls p).keys (v p) r = draw p (merge ls v xs) r := by
    rw [draw,lookup _ _ _ sep r mem]
    by_cases e : r.body.pool = p
    · simp [e]
    have z := (h.1 r mem).2.1
    rw [hi,if_neg e] at z
    rw [if_neg e]; omega
  refine ⟨⟨row,h.2.2⟩,?_,?_⟩
  · intro r mem e
    simpa [rules,e] using (h.1 r mem).2.2
  rw [← total_exact _ _ _ _ _ _ (show fits p (merge ls v xs) c (ls p).keys xs (v p) from
    ⟨row,h.2.2⟩),interchange]
  exact h.2.1

theorem local_back (f : Allocation) (h : fits p f c (ls p).keys xs (v p))
    (ok : guarded p a (ls p).keys xs (v p))
    (b : ∀ r ∈ xs, low r ≤ f r.key ∧ f r.key ≤ high r)
    (e : total p (atKey f) xs = t) :
    plan p a (ls p).keys xs c t (v p) := by
  refine ⟨?_,?_,h.2⟩
  · intro r mem
    have z : charge (ls p).keys (v p) r = draw p f r := h.1 r mem
    rw [z]
    by_cases eq : r.body.pool = p
    · simp only [lo,hi,rules,draw,eq,if_true]
      exact ⟨(b r mem).1,(b r mem).2,ok r mem eq⟩
    simp [lo,hi,rules,draw,eq]
  rw [← e,← total_exact _ _ _ _ _ _ h,interchange]
  rfl

end Obligations.Audit.BookCell
