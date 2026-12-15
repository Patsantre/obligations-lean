import Audit.BookPayersPriority
namespace Obligations.Audit.BookPayers
open IndependentGuarantee.Variation ReturnCapacity

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
open ReturnRegister
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (t : Moment)


open BookTransferLog (Back account paid)
def projectionRow (id : String) : List Back :=
  [(id,⟨t,.principal,some "т",BookUnified.contribution⟩)]

def history (i : K) (id : String) (ps : List (Posting K)) :=
  ∀ u : Moment, ∃ rs, (account (projectionRow t id)).returnsThrough u = .ok rs ∧
    paid rs = used ps u i

theorem coincide (date : singleDate cs t) (i : K) (id : String) (ps : List (Posting K))
    (ok : Legal ls cs ps) (p : received ps .principal i = BookUnified.contribution)
    (s : received ps .surety i = 0) : history t i id ps := by
  intro u
  have time (r : Posting K) (m : r ∈ ps) :=
    date r.row (by rw [←ok.1.1];exact List.mem_map_of_mem _ m)
  rw [usage t ps time,p,s,Nat.add_zero,BookTransferLog.run]
  unfold projectionRow
  rw [BookTransferLog.advance]
  cases e : u.before t with
  | false =>
    rw [if_pos (show BookTransferLog.through t u from e)]
    exact ⟨_,rfl,rfl⟩
  | true =>
    rw [if_neg (show ¬BookTransferLog.through t u by simp [BookTransferLog.through,e])]
    exact ⟨_,rfl,rfl⟩

end Obligations.Audit.BookPayers
