import Audit.CapitalDecision

namespace Obligations.Audit.CapitalClosing
open IndependentGuarantee Variation CapitalOrder CapitalDecision CapitalPreparation
open ReturnCapacity ReturnRegister CapitalLedger
variable {K P : Type}

private theorem fromRev {α : Type} (x : α) (xs : List α) (mem : x ∈ xs.reverse) : x ∈ xs := by
  have last (y : α) (ys : List α) (m : x ∈ ys ++ [y]) : x = y ∨ x ∈ ys := by
    induction ys with
    | nil => exact .inl (by simpa using m)
    | cons z zs ih =>
      rcases List.mem_cons.mp m with e | e
      · exact .inr (List.mem_cons.mpr (.inl e))
      exact (ih e).imp id (fun h => .tail _ h)
  induction xs with
  | nil => exact mem
  | cons y ys ih =>
    rw [List.reverse_cons] at mem
    exact List.mem_cons.mpr ((last y _ mem).imp id ih)

def Visible (t : Moment) (xs : List (K × Reimbursement K)) :=
  ∀ x ∈ xs, t.before x.2.atTime = false

theorem credits [DecidableEq K] (m : Recourse K P) (t : Moment) (cs : List (Reimbursement K))
    (h : m.returnsThrough t = .ok cs) : ∀ r ∈ cs, t.before r.atTime = false := by
  unfold Recourse.returnsThrough at h
  split at h
  case h_2 =>
    change Except.ok _ = _ at h
    cases h
    intro r mem
    obtain ⟨⟨d,n⟩,e,rfl⟩ := List.mem_map.mp mem
    simpa [byTime] using (List.mem_filter.mp e).2
  replace h := passed h
  rcases h with ⟨xs,run,h⟩
  have v : Visible t xs := by
    refine invariant (Visible t) run (by simp [Visible]) ?_
    rintro ⟨i,r⟩ acc b old step
    dsimp only at step
    repeat' first
      | (change Except.ok _ = _ at step; cases step; exact old)
      | (change Except.error _ = _ at step; cases step)
      | split at step
    all_goals
      change Except.ok _ = _ at step
      cases step
      intro x mem
      rcases List.mem_cons.mp mem with rfl | m
      · simp [byTime] at *
        assumption
      exact old _ m
  split at h
  all_goals
    replace h := passed h
    rcases h with ⟨_,_,h⟩
    change Except.ok _ = _ at h
    cases h
    intro r mem
    obtain ⟨x,e,rfl⟩ := List.mem_map.mp mem
    exact v _ (fromRev x xs e)

theorem received (t : Moment) (cs : List (Row K)) (h : ∀ r ∈ cs, t.before r.atTime = false) :
    amount cs t = sum Reimbursement.amount cs := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    rw [sum,← ih (fun y m => h y (.tail _ m))]
    simp [amount,h x (.head _)]

theorem full (t : Moment) (ls : List (RecoveryLine K))
    (h : ∀ l ∈ ls, t.before l.atTime = false) :
    tally RecoveryLine.atTime RecoveryLine.reimbursable ls t = TraceCover.sum ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    change _ = x.reimbursable + TraceCover.sum xs
    rw [← ih (fun y m => h y (.tail _ m))]
    simp [tally,h x (.head _)]

theorem seen (t : Moment) (xs : List Moment) (h : Descending t xs) :
    ∀ x ∈ xs, t.before x = false := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y m
    rcases List.mem_cons.mp m with rfl | m
    · exact h.1
    exact ih h.2.2 _ m

variable [DecidableEq K] [DecidableEq P]
variable (f : File K P) (m : Recourse K P) (t : Moment) (own : Bool) (tr : RecoveryTrace K P)

theorem dated (h : f.recoveryTrace m t own = .ok tr) :
    (∀ l ∈ tr.result.outlays, t.before l.atTime = false) ∧
    (∀ r ∈ tr.credits, t.before r.atTime = false) := by
  refine ⟨?_,credits m t _ (CapitalTrace.recorded f m t own tr h).1⟩
  obtain ⟨p,hp,rfl,_⟩ := (joint f m t own tr).mp h
  intro l mem
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
  exact seen t _ (order f m t own p hp) a.atTime
    (List.mem_map.mpr ⟨a,fromRev a p.payments ma,rfl⟩)

def remaining (plan : List (Posting K)) (cut : Moment) :=
  sum (due tr plan cut) (ids tr.result.outlays tr.credits)

theorem closing (h : f.recoveryTrace m t own = .ok tr)
    (ps : List (Posting K)) (legal : Legal tr.result.outlays tr.credits ps) :
    remaining tr ps t + tr.result.repaid =
      tr.result.regular + tr.result.byAgreement + tr.result.bySeparatePermission := by
  obtain ⟨ls,cs⟩ := dated f m t own tr h
  have eq := (reconcile tr ps legal t).2
  unfold covered at eq
  rw [full _ _ ls,received _ _ cs] at eq
  rw [(CapitalTrace.totals f m t own tr h).1,(TraceCover.allRows tr t).1]
  exact eq

theorem principal (h : f.recoveryTrace m t own = .ok tr)
    (ps : List (Posting K)) (legal : Legal tr.result.outlays tr.credits ps) :
    tr.result.onPrincipal = Money.paymentDuty tr.state.initial.principal tr.state.initial.guarantor
      (Transfer.mk tr.state.initial.subject) (remaining tr ps t + tr.liability.due) := by
  have eq := closing f m t own tr h ps legal
  have e : remaining tr ps t =
      tr.result.regular + tr.result.byAgreement + tr.result.bySeparatePermission - tr.result.repaid := by
    omega
  rw [e]
  rfl

theorem all_zero (xs : List K) (v : K → Nat) :
    sum v xs = 0 ↔ ∀ i ∈ xs, v i = 0 := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    rw [sum]
    constructor
    · intro e k m
      rcases List.mem_cons.mp m with rfl | m
      · omega
      exact ih.mp (by omega) _ m
    · intro z
      rw [z x (.head _),ih.mpr (fun k m => z k (.tail _ m)),Nat.zero_add]

theorem absent (ls : List (RecoveryLine K)) (k : K) (miss : k ∉ ls.map RecoveryLine.demand) :
    gross ls t k = 0 := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mem_cons] at miss
    have e := ih (by simpa using miss.2)
    simpa [gross,tally,Ne.symm miss.1] using e

theorem discharged (h : f.recoveryTrace m t own = .ok tr)
    (ps : List (Posting K)) (legal : Legal tr.result.outlays tr.credits ps) :
    tr.result.onPrincipal = none ↔ (∀ k, due tr ps t k = 0) ∧ tr.liability.due = 0 := by
  rw [principal f m t own tr h ps legal,Money.paymentDuty]
  have e : remaining tr ps t = 0 ↔ ∀ k, due tr ps t k = 0 := by
    unfold remaining
    rw [all_zero]
    constructor
    · intro z k
      by_cases mem : k ∈ tr.result.outlays.map RecoveryLine.demand
      · exact z _ ((mem_keys ..).mpr (List.mem_append_of_mem_left _ mem))
      simp [due,absent t _ _ mem]
    exact fun z k _ => z k
  split
  · rename_i eq
    exact iff_of_true rfl ⟨e.mp (by omega),by omega⟩
  · rename_i ne
    constructor
    · intro bad; contradiction
    · rintro ⟨z,l⟩
      exact False.elim (ne (by rw [e.mpr z,l]))

theorem independent (h : f.recoveryTrace m t own = .ok tr)
    (ps qs : List (Posting K)) (a : Legal tr.result.outlays tr.credits ps)
    (b : Legal tr.result.outlays tr.credits qs) : remaining tr ps t = remaining tr qs t := by
  have x := closing f m t own tr h ps a
  have y := closing f m t own tr h qs b
  omega

/-- Для обоих внешних расчётов достаточно подготовить документы и
найти одно распределение. Вывод о полном погашении одинаков для всех. -/
theorem result_iff (r : Recovery P K) :
    (if own then f.recovery m t else f.performanceRecovery m t) = .ok r ↔
      ∃ p, f.prepareRecovery m t own = .ok p ∧ r = (candidate p).result ∧
        (∃ ps, Legal r.outlays r.returns ps) ∧
        ∀ ps, Legal r.outlays r.returns ps →
          (∃ alloc, Common (candidate p) ps t alloc) ∧
          (r.onPrincipal = none ↔ (∀ k, due (candidate p) ps t k = 0) ∧ r.ownLiability.due = 0) := by
  have eq : (if own then f.recovery m t else f.performanceRecovery m t) =
      (f.recoveryTrace m t own).map RecoveryTrace.result := by cases own <;> rfl
  rw [eq]
  constructor
  · intro run
    cases e : f.recoveryTrace m t own with
    | error err => rw [e] at run; contradiction
    | ok x =>
      rw [e] at run
      change Except.ok x.result = _ at run
      cases run
      obtain ⟨p,hp,rfl,posts,alloc,w⟩ := (joint f m t own x).mp e
      refine ⟨p,hp,rfl,⟨posts,w.plan⟩,?_⟩
      intro ps legal
      exact ⟨assemble _ ps t legal,discharged f m t own _ e ps legal⟩
  · rintro ⟨p,hp,rfl,plans,_⟩
    rw [(feasible f m t own p hp).mpr plans]
    rfl

end Obligations.Audit.CapitalClosing
