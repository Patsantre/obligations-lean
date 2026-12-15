import Audit.BookPortionTests
import Obligations.TransferDocuments
namespace Obligations.Audit.BookLetters
open ClaimTransfer
variable {K P : Type}

def gaps (xs : List (LinkReport K P)) :=
  (xs.filter fun x => x.passed && !x.established).map LinkReport.deal

theorem pending (r : Review K P) (xs : List (LinkReport K P)) :
    (xs.foldl Review.read r).unproved = r.unproved ++ gaps xs := by
  induction xs generalizing r with
  | nil => simp [gaps]
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    cases a : x.passed <;> cases b : x.established <;> simp [Review.read,gaps,a,b,List.filter]

theorem silent (r : Review K P) (xs : List (LinkReport K P))
    (h : ∀ x ∈ xs, x.notified = false) :
    (xs.foldl Review.read r).advice = r.advice := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih _ (fun y m => h y (by simp [m]))]
    simp [Review.read,h x (by simp)]

theorem boundary (r : Review K P) (xs ys : List (LinkReport K P)) (l : LinkReport K P)
    (yes : l.notified = true) (no : ∀ x ∈ ys, x.notified = false) :
    let a := ((xs ++ [l] ++ ys).foldl Review.read r).advice
    let missing := r.unproved ++ gaps (xs ++ [l])
    a = ⟨l.named,some l.deal,missing,
      if !missing.isEmpty && l.reasonableTimeElapsed then
        some (xs.foldl Review.read r).advice.notifiedPayee else none⟩ := by
  rw [List.foldl_append,silent _ ys no]
  have z := pending r (xs ++ [l])
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,Review.read] at z ⊢
  simp only [yes,z,if_true]

end Obligations.Audit.BookLetters
