import Audit.BookDirectionLogSolve
namespace Obligations.Audit.BookDirectionLog
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister PaymentAllocation
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (cs : List (Row K)) (mode : Reading)
    (prior : List (Posting K)) (a : Instruction K)
variable (as_ : List (Instruction K)) (ps qs : List (Posting K))

variable (r : Row K) (i : K)

def later := ∀ a ∈ as_, a.row.atTime.before r.atTime = true

theorem fixed (h : later as_ r) :
    replay ls (r::cs) .current prior as_ = replay ls cs .current prior as_ := by
  induction as_ generalizing prior with
  | nil => rfl
  | cons a tail ih =>
    have e : before ls (r::cs) .current prior a = before ls cs .current prior a := by
      simp [before,room,spare,direct,tally,h a (.head _)]
    have n : next ls (r::cs) .current prior a = next ls cs .current prior a := by
      simp [next,e]
    rw [replay,replay,n]
    cases next ls cs .current prior a with
    | error => rfl
    | ok p =>
      simp only
      rw [ih _ (fun b m => h b (.tail _ m))]

theorem extend_iff (named : r.demand = some i) (h : later as_ r) :
    settled ls (r::cs) .current as_ ps ↔
      settled ls cs .current as_ ps ∧ r.amount ≤ BookRevisit.ceiling ls cs ps r.atTime i := by
  have add := BookRevisit.added cs i r named
  unfold settled
  rw [←replay_iff,←replay_iff,fixed _ _ _ _ _ h,←add.1]
  constructor
  · rintro ⟨eq,run,law⟩
    have prev := BookRevisit.restrict ls cs _ add ps law
    exact ⟨⟨eq,run,prev⟩,(BookRevisit.exact_ceiling ls cs ps i prev r named).mp law⟩
  rintro ⟨⟨eq,run,prev⟩,le⟩
  exact ⟨eq,run,(BookRevisit.exact_ceiling ls cs ps i prev r named).mpr le⟩

theorem feasible (named : r.demand = some i) (h : later as_ r)
    (old : settled ls cs .current as_ ps) :
    (∃ qs, settled ls (r::cs) .current as_ qs) ↔
      r.amount ≤ BookRevisit.ceiling ls cs ps r.atTime i := by
  constructor
  · rintro ⟨qs,new⟩
    obtain ⟨prev,le⟩ := (extend_iff _ _ _ _ _ _ named h).mp new
    exact unique _ _ _ _ _ _ prev old ▸ le
  exact fun le => ⟨ps,(extend_iff _ _ _ _ _ _ named h).mpr ⟨old,le⟩⟩

end Obligations.Audit.BookDirectionLog
