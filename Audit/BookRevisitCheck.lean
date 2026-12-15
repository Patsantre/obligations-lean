import Audit.BookRevisitRepair
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract completes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (old new : List (Row K))
variable (lock : K → Bool) (ps qs : List (Posting K))

open DatedObservations

def check :=
  review ls new && (origin :: dates ls new).all fun t =>
    ((ids ls new).all fun k => decide (lock k = true → used ps t k ≤ cap ls new t k)) &&
    decide (sum (loose lock (used ps t)) (ids ls new) ≤ sum (capacity ls new lock t) (ids ls new))

theorem finite (h : refines old new) (ok : Legal ls old ps) :
    check ls new lock ps = true ↔ review ls new = true ∧ ∀ t, enough ls new lock ps t := by
  simp only [check,enough,Bool.and_eq_true,List.all_eq_true,decide_eq_true_iff]
  refine ⟨?_,fun w => ⟨w.1,fun a _ => w.2 a⟩⟩
  rintro ⟨valid,someTimes⟩
  refine ⟨valid,fun t => ?_⟩
  obtain ⟨a,m,past,e⟩ := representative (dates ls new) t
  have u : used ps a = used ps t := by
    funext i
    apply same (fun r : Posting K => r.row.atTime) (fun r => r.share i) ps
    intro x mx
    apply e
    apply List.mem_append_of_mem_right
    rw [←h.1,←ok.1.1]
    simpa only [List.map_map,Function.comp] using mx
  obtain ⟨saved,room⟩ := someTimes a m
  rw [←u]
  exact ⟨fun k mk lk => Nat.le_trans (saved k mk lk) (mono _ _ _ _ past k),
    Nat.le_trans room (sum_le _ _ _ (fun k _ => monotone_capacity _ _ _ _ _ past k))⟩

theorem check_iff (h : refines old new) (ok : Legal ls old ps) :
    check ls new lock ps = true ↔ possible ls new lock ps := by
  rw [finite _ _ _ _ _ h ok]
  exact ⟨fun a => ⟨_,sufficient _ _ _ _ _ h ok a.1 a.2⟩,necessary _ _ _ _ _ h ok⟩

def reconsider : Option (List (Posting K)) :=
  if conflicts ls new ps = [] then some ps
  else if check ls new lock ps then some (repair ls new lock ps) else none

theorem success (h : refines old new) (ok : Legal ls old ps) :
    (∃ out, reconsider ls new lock ps = some out) ↔ possible ls new lock ps := by
  unfold reconsider
  split
  · rename_i same
    exact iff_of_true ⟨_,rfl⟩ ⟨ps,(clear_iff _ _ _ _ h ok).mp same,fun _ _ => rfl⟩
  rw [←check_iff _ _ _ _ _ h ok]
  split <;> simp_all

theorem sound_result (h : refines old new) (ok : Legal ls old ps)
    (got : reconsider ls new lock ps = some qs) :
    Legal ls new qs ∧ preserves lock ps qs := by
  unfold reconsider at got
  split at got
  · rename_i same
    cases got
    exact ⟨(clear_iff _ _ _ _ h ok).mp same,fun _ _ => rfl⟩
  split at got
  · rename_i yes
    cases got
    have a := (finite _ _ _ _ _ h ok).mp yes
    exact sufficient _ _ _ _ _ h ok a.1 a.2
  cases got

end Obligations.Audit.BookRevisit
