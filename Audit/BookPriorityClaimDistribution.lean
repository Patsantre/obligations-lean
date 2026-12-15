import Audit.BookPriorityClaimHistory
namespace Obligations.Audit.BookPriorityClaim
open PluralObligation SolidaryCreditors
variable {n face : Nat}

variable {r : Receipt n}

def balanced (s : Distribution r) :=
  sumMembers n s.book.claimAmount = s.book.remaining

theorem retained (d : Division n r.credited) :
    balanced (distribute r d) ∧ ∀ j, (distribute r d).book.claimAmount j =
      if j = r.receiver then 0 else d.amount j := by
  have cap : d.amount r.receiver ≤ r.credited :=
    Nat.le_trans (BookMatrix.le_total d.amount _) (Nat.le_of_eq d.covers)
  have e : (distribute r d).book.claimAmount = BookMatrix.drop d.amount r.receiver := by
    funext j
    by_cases h : j = r.receiver
    · simp [distribute,Account.claimAmount,Account.post,Account.start,Account.attributed,
        Account.remaining,Account.creditable,Account.received,h,BookMatrix.drop,Nat.min_eq_left cap]
    simp [distribute,Account.claimAmount,Account.post,Account.start,Account.attributed,
      BookMatrix.drop,h,Ne.symm h]
  refine ⟨?_,fun j => congrFun e j⟩
  unfold balanced
  rw [e]
  have z := BookMatrix.erase d.amount r.receiver
  rw [d.covers] at z
  simp [distribute,Account.post,Account.start,Account.creditable,Account.claimAmount,
    Account.attributed,Account.remaining,Account.received,Nat.min_eq_left cap]
  omega

theorem forward (s : Distribution r) (h : balanced s) (i : Fin n) (k : Nat) :
    balanced (s.forward i k) ∧ ∀ j, (s.forward i k).book.claimAmount j =
      s.book.claimAmount j - (if i = j then k else 0) := by
  have cap := Nat.le_trans (BookMatrix.le_total s.book.claimAmount i) (Nat.le_of_eq h)
  have b : s.book.creditable i k = min k (s.book.claimAmount i) := by
    rw [Account.creditable,Nat.min_eq_left cap]
  have e (j) : (s.forward i k).book.claimAmount j =
      s.book.claimAmount j - (if i = j then k else 0) := by
    by_cases a : i = j
    · subst j
      simp only [Distribution.forward,Account.claimAmount,Account.post,Account.attributed,
        List.foldr,if_true,b]
      omega
    simp [Distribution.forward,Account.claimAmount,Account.post,Account.attributed,a]
  refine ⟨?_,e⟩
  have w : (s.forward i k).book.claimAmount = fun j =>
      if j = i then s.book.claimAmount i - k else s.book.claimAmount j := by
    funext j
    rw [e]
    by_cases a : j = i <;> simp [a,Ne.symm]
  have x := RecourseAllocation.replaced_sum i s.book.claimAmount (s.book.claimAmount i - k)
  rw [← w,h] at x
  have y := s.book.conserved i k
  rw [b] at y
  unfold balanced
  change _ = (s.book.post i k).remaining
  omega

def paidTo (xs : List (Fin n × Nat)) (j : Fin n) :=
  xs.foldr (fun p a => if p.1 = j then p.2 + a else a) 0

def ledger (s : Distribution r) (xs : List (Fin n × Nat)) :=
  xs.foldl (fun u p => u.forward p.1 p.2) s

theorem transfers (s : Distribution r) (h : balanced s) (xs : List (Fin n × Nat)) :
    balanced (ledger s xs) ∧ ∀ j, (ledger s xs).book.claimAmount j =
      s.book.claimAmount j - paidTo xs j := by
  induction xs generalizing s with
  | nil => exact ⟨h,fun _ => rfl⟩
  | cons p xs ih =>
    obtain ⟨u,v⟩ := forward s h p.1 p.2
    obtain ⟨a,b⟩ := ih _ u
    refine ⟨a,fun j => ?_⟩
    change (ledger (s.forward p.1 p.2) xs).book.claimAmount j = _
    rw [b,v]
    by_cases e : p.1 = j <;> simp [paidTo,e,Nat.sub_sub]

end Obligations.Audit.BookPriorityClaim
