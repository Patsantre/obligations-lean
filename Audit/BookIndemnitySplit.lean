import Audit.BookIndemnityRows
namespace Obligations.Audit.BookIndemnity
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512

abbrev Targets := String → Nat

def possible (xs : Book) (t : Targets) (f : Allocation) :=
  (∀ r ∈ xs, low r ≤ f r.key ∧ f r.key ≤ high r) ∧
  ∀ p, total p (atKey f) xs = t p

def within (xs : Book) (t : Targets) :=
  ∀ p, total p low xs ≤ t p ∧ t p ≤ total p high xs

def next (r : Line) (xs : Book) (t : Targets) :=
  min (high r) (t r.body.pool - total r.body.pool low xs)

def rest (r : Line) (xs : Book) (t : Targets) : Targets :=
  fun p => if r.body.pool = p then t p - next r xs t else t p

def assign : Book → Targets → Allocation
  | [],_ => fun _ => 0
  | r::xs,t => fun id =>
    if id = r.key then next r xs t else assign xs (rest r xs t) id

theorem necessary (xs : Book) (t : Targets) (f : Allocation) (h : possible xs t f) :
    within xs t := by
  intro p
  rw [← h.2 p]
  exact ⟨monotone _ _ _ _ (fun r m => (h.1 r m).1),monotone _ _ _ _ (fun r m => (h.1 r m).2)⟩

theorem step (r : Line) (xs : Book) (t : Targets) (range : ∀ x ∈ r::xs, low x ≤ high x)
    (ok : within (r::xs) t) :
    (low r ≤ next r xs t ∧ next r xs t ≤ high r ∧ next r xs t ≤ t r.body.pool) ∧
    within xs (rest r xs t) := by
  have h := ok r.body.pool
  simp only [total,if_true] at h
  have bounds := range r (.head _)
  have order := monotone r.body.pool low high xs (fun x m => range x (.tail _ m))
  constructor
  · unfold next; omega
  intro p
  by_cases eq : r.body.pool = p
  · subst p
    simp only [rest,if_true,next]
    omega
  simpa [total,rest,eq] using ok p

theorem same_total (xs : Book) (p : String) (f g : Line → Nat)
    (eq : ∀ x ∈ xs, f x = g x) : total p f xs = total p g xs :=
  Nat.le_antisymm (monotone p _ _ xs (fun x m => Nat.le_of_eq (eq x m)))
    (monotone p _ _ xs (fun x m => Nat.le_of_eq (eq x m).symm))

theorem construct (xs : Book) (t : Targets) (sep : Separate xs)
    (range : ∀ x ∈ xs, low x ≤ high x) (ok : within xs t) :
    possible xs t (assign xs t) := by
  induction xs generalizing t with
  | nil =>
    refine ⟨by simp,fun p => ?_⟩
    exact Nat.le_antisymm (ok p).1 (ok p).2
  | cons r xs ih =>
    obtain ⟨⟨l,h,cap⟩,good⟩ := step r xs t range ok
    have tail := ih _ sep.2 (fun x m => range x (.tail _ m)) good
    have same (x : Line) (m : x ∈ xs) :
        assign (r::xs) t x.key = assign xs (rest r xs t) x.key := by
      simp only [assign,if_neg (sep.1 x m)]
    constructor
    · intro x m
      cases m with
      | head => simp only [assign,if_true]; exact ⟨l,h⟩
      | tail _ mem => rw [same _ mem]; exact tail.1 _ mem
    intro p
    rw [total,same_total xs p (atKey (assign (r::xs) t)) (atKey (assign xs (rest r xs t))) same,tail.2 p]
    simp only [atKey,assign,if_true,rest]
    split
    · rename_i eq; subst p; omega
    simp

theorem exact_split (xs : Book) (t : Targets) (sep : Separate xs)
    (range : ∀ x ∈ xs, low x ≤ high x) :
    (∃ f, possible xs t f) ↔ within xs t :=
  ⟨fun ⟨f,h⟩ => necessary _ _ f h,fun ok => ⟨_,construct _ _ sep range ok⟩⟩

end Obligations.Audit.BookIndemnity
