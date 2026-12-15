import Audit.BookIndemnityBalance
namespace Obligations.Audit.BookIndemnity
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512

variable {xs ys : Book}

def sameFiles (xs ys : Book) := ∀ r, r ∈ xs ↔ r ∈ ys

theorem clean_equiv (a : Accounts) (h : sameFiles xs ys) : clean a xs ↔ clean a ys := by
  unfold sameFiles at h
  simp only [clean,Coherent,h]

theorem lift_copy (h : sameFiles xs ys) (ok : Coherent ys) (r : Line) (m : r ∈ compact xs) :
    r ∈ compact ys := by
  have x := (h r).mp (source _ _ m)
  obtain ⟨z,mem,e,b,v⟩ := covers ys ok r x
  have eq : z.value = r.value := by
    rcases v with none|same
    · have old := (List.mem_filter.mp (origin _ r m)).2
      cases a : z.value with
      | none => exact none.symm
      | some n =>
        have seen : xs.any (fun w => w.key == r.key && w.value.isSome) :=
          List.any_eq_true.mpr ⟨z,(h z).mpr (source _ _ mem),by simp [a,e]⟩
        simp [none,seen] at old
    exact same
  have zr : z = r := by cases z; cases r; simp_all
  exact zr ▸ mem

theorem compact_equiv (h : sameFiles xs ys) (x : Coherent xs) (y : Coherent ys) :
    sameFiles (compact xs) (compact ys) :=
  fun r => ⟨lift_copy h y r,lift_copy (fun z => (h z).symm) x r⟩

def hide (r : Line) (f : Line → Nat) : Line → Nat :=
  fun x => if x.key = r.key then 0 else f x

theorem take_one (p : String) (f : Line → Nat) (r : Line) (m : r ∈ ys) :
    (if r.body.pool = p then f r else 0) + total p (hide r f) ys ≤ total p f ys := by
  induction ys with
  | nil => cases m
  | cons x ys ih =>
    rw [total,total]
    cases m with
    | head =>
      have h := monotone p (hide r f) f ys (by intro a _; unfold hide; split <;> omega)
      simp only [hide,if_true] at *
      split <;> omega
    | tail _ t =>
      have h := ih t
      have le : hide r f x ≤ f x := by unfold hide; split <;> omega
      by_cases eq : x.body.pool = p <;> simp only [eq,if_true,if_false] <;> omega

theorem subset (p : String) (f : Line → Nat) (s : Separate xs) (incl : ∀ x ∈ xs, x ∈ ys) :
    total p f xs ≤ total p f ys := by
  induction xs generalizing f with
  | nil => exact Nat.zero_le _
  | cons r xs ih =>
    have part := ih (hide r f) s.2 (fun x m => incl x (.tail _ m))
    rw [same_total xs p (hide r f) f (fun x m => if_neg (s.1 x m))] at part
    rw [total]
    exact Nat.le_trans (Nat.add_le_add_left part _) (take_one p f r (incl r (.head _)))

theorem invariant (h : sameFiles xs ys) (x : Coherent xs) (y : Coherent ys)
    (p : String) (f : Line → Nat) : total p f (compact xs) = total p f (compact ys) := by
  have eq := compact_equiv h x y
  exact Nat.le_antisymm (subset _ _ (separate _) (fun z => (eq z).mp))
    (subset _ _ (separate _) (fun z => (eq z).mpr))

theorem stable (a : Accounts) (h : sameFiles xs ys) (f : Allocation) :
    settled a xs f ↔ settled a ys f := by
  by_cases good : clean a xs
  · have other := (clean_equiv a h).mp good
    have totals := invariant h good.1 other.1
    unfold sameFiles at h
    simp only [settled,good,other,h,totals]
  have no := mt (clean_equiv a h).mpr good
  simp [settled,good,no]

theorem duplicate_safe (a : Accounts) (r : Line) (mem : r ∈ xs) (f : Allocation) :
    settled a (r::xs) f ↔ settled a xs f :=
  stable a (fun x => by
    rw [List.mem_cons]
    exact ⟨fun e => e.elim (fun eq => eq.symm ▸ mem) id,Or.inr⟩) f

end Obligations.Audit.BookIndemnity
