import Audit.BookRevisitClash
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract completes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (old new : List (Row K))
variable (lock : K → Bool) (ps qs : List (Posting K))

variable (notices : List (Notice K)) (cut finish : Moment)

def window : Moment → List Moment → Prop
  | a,[] => finish.before a = false
  | a,b::bs => b.before a = false ∧ window b bs

def snapshots (ts : List Moment) := ts.map (fun a => view old cut a notices)

theorem chronological (a : Moment) (ts : List Moment) (ord : window finish a ts) :
    increasing (view old cut a notices) (snapshots old notices cut ts)
      (view old cut finish notices) := by
  induction ts generalizing a with
  | nil => exact grows old cut a finish ord notices
  | cons b ts ih => exact ⟨grows old cut a b ord.1 notices,ih b ord.2⟩

theorem archive_iff (a : Moment) (ts : List Moment) (ord : window finish a ts)
    (ok : Legal ls (view old cut a notices) ps) :
    (∃ out, follow ls (view old cut finish notices) lock (snapshots old notices cut ts) ps =
      some out) ↔
      check ls (view old cut finish notices) lock ps = true := by
  have inc := chronological old notices cut finish a ts ord
  rw [path_iff _ _ _ _ _ _ inc ok,check_iff _ _ _ _ _ (lastRefines _ _ _ inc) ok]

theorem unseen (n : Notice K) (asOf : Moment)
    (h : cut.before n.paid = true ∨ asOf.before n.known = true) :
    view old cut asOf (n::notices) = view old cut asOf notices := by
  rcases h with h|h <;> simp [view,visible,byTime,h]

theorem future_zero (n : Notice K) (t : Moment) (asOf : Moment)
    (h : t.before n.paid = true) (i : K) :
    direct (view old cut asOf (n::notices)) t i = direct (view old cut asOf notices) t i := by
  rw [view]; split
  · simp [direct,tally,entered,h]
  rfl

end Obligations.Audit.BookRevisit
