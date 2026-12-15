import Audit.BatchAccounts
import Audit.SetoffAmountConsistency

namespace Obligations.Audit.BatchWitness
open Setoff Discharge BatchDelta Consistency Composition
open Surety (Moment)
variable {P : Type} [DecidableEq P]
variable (id : String) {seen : Moment} {base : Book String P}

def silent (ms : List Match) := ∀ m ∈ ms, m.declaration ≠ id

theorem extend {s : Stage P} {rs rows : List (Record String P)} {ms out : List Match}
    (other : s.notice.id ≠ id) (h : Trace seen s rs ms rows out)
    (start : silent id ms) : silent id out := by
  induction h with
  | start => exact start
  | add _ x _ eq _ _ _ ih =>
    intro m mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact fun same => other (eq.symm.trans same)
    exact ih m old

theorem chain (xs : List (Stage P)) (w z : Working base seen)
    (other : ∀ s ∈ xs, s.notice.id ≠ id)
    (start : silent id w.entries) (run : PostedInSequence seen xs w z) : silent id z.entries := by
  induction xs generalizing w with
  | nil => cases run; exact start
  | cons s xs ih =>
    obtain ⟨next,h,_,tail⟩ := run
    exact ih next (fun t m => other t (.tail _ m))
      (extend id (other s (.head _)) (post seen s w next h) start) tail

variable (b : Book String P) (ns : List (Notice P)) (cut known : Moment) (l : Result P)

theorem denied (run : evaluate b ns known = .ok l) (n : Notice P) (listed : n ∈ ns)
    (no : n.permitted known = some false) :
    l.entries.filter (·.declaration == n.id) = [] := by
  obtain ⟨xs,plan,_,_,last,h,rfl⟩ := evaluate_replays b ns known l run
  have other : ∀ s ∈ byDecision xs, s.notice.id ≠ n.id := by
    intro s m same
    have eq := BatchIdentity.unique b ns known xs plan n s.notice listed
      (SetoffStages.ordered known ns b xs plan s m).1 same
    exact (BatchStages.allowed known b ns xs plan s m).2 (eq.symm ▸ no)
  have clear := chain n.id _ _ last other (by intro m mem; cases mem) h
  change last.entries.reverse.filter (·.declaration == n.id) = []
  apply Untouched.filtered
  intro m mem
  exact (beq_eq_false_iff_ne _ _).mpr (clear m (MoveDates.reverseMember mem))

def common :=
  Witness (SetoffPostingConsistency.model P) ⟨(b,ns),cut,known,()⟩ l ∧
  (∀ n ∈ ns, ∀ k, SetoffTargetBalance.postedTo l n.id k =
    if n.active.target = k ∨ n.passive.target = k then l.applied n.id else 0) ∧
  (∀ k u, BatchRows.uses k u l.book.records ≤
    BatchRows.uses k u (sourceBook b (ns.eraseDups.map (·.id))).records + 1) ∧
  (∀ m ∈ l.entries, SetoffPostingConsistency.UnitsExcluded l m) ∧
  (∀ n ∈ ns, n.active.limitationExpired.atTime known = some true →
    Witness (SetoffAmountConsistency.barredModel P) ⟨(b,n),cut,known,()⟩
      (l.entries.filter (·.declaration == n.id)))

theorem joint (run : evaluate b ns known = .ok l) : common b ns cut known l := by
  refine ⟨SetoffPostingConsistency.posting_witness _ run,?_,BatchStages.once known b ns l run,
    SetoffPostingConsistency.matched_units_excluded b ns known l run,?_⟩
  · intro n m k
    exact BatchAccounts.target n k b ns known l run m
  intro n m expired
  rw [denied b ns known l run n m (activeLimitationBars n known expired)]
  obtain ⟨ms,h,w⟩ := SetoffAmountConsistency.barred_realizable
    (⟨(b,n),cut,known,()⟩ : Assessment (Book String P × Notice P) Unit) expired
  have eq : ms = [] := h
  subst ms
  exact ⟨rfl,w⟩

theorem fromSteps (raw : List (Stage P)) (plan : noticeStages b ns known = .ok raw)
    (steps : ReplayedInOrder b ns known (byDecision raw) l) : common b ns cut known l :=
  joint b ns cut known l ((evaluate_iff_steps ..).mpr ⟨raw,plan,steps⟩)

end Obligations.Audit.BatchWitness
