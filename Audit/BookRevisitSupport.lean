import Audit.BookPayersTiming
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract completes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (old new : List (Row K))

def supported (i : K) := i ∈ ls.map RecoveryLine.demand

theorem present (cs : List (Row K)) (i : K) (h : supported ls i) :
    i ∈ ids ls cs :=
  (mem_keys ..).mpr (List.mem_append_of_mem_left _ h)

theorem empty (t : Moment) (i : K) (h : ¬ supported ls i) : gross ls t i = 0 := by
  unfold supported at h
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simpa [gross,tally,Ne.symm h.1] using
      (show (if t.before a.atTime then gross ls t i else gross ls t i) = 0 by simp [ih h.2])

theorem supported_share (ps : List (Posting K)) (ok : Legal ls old ps)
    (p : Posting K) (m : p ∈ ps) (i : K) (pos : p.share i ≠ 0) : supported ls i := by
  apply Classical.byContradiction
  intro miss
  have z (t : Moment) : used ps t i = 0 := by
    have l := ok.2 t i
    rw [empty ls t i miss] at l
    omega
  exact pos (BookPayers.noShare ps i z p m)

theorem total_eq (ks : List K) (d : distinct ks) (f : K → Nat) :
    BookTransferLog.total f ks = sum f ks := by
  induction ks with
  | nil => rfl
  | cons a ks ih => rw [BookTransferLog.total,if_neg d.1,ih d.2,sum]

theorem unchanged_sum (f : K → Nat) (h : ∀ i, f i ≠ 0 → supported ls i) :
    sum f (ids ls old) = sum f (ids ls new) := by
  rw [←total_eq (ids ls old) (nodup _),←total_eq (ids ls new) (nodup _)]
  exact BookTransferLog.invariant _ _ _ (fun i p =>
    iff_of_true (present _ _ _ (h i p)) (present _ _ _ (h i p)))

end Obligations.Audit.BookRevisit
