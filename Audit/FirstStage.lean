import Audit.PaidBefore

namespace Obligations.Audit.FirstStage
open ClaimTransfer LedgerGrid FileFlow
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (c : Series String P I) (x : Stage String P)

def kept (s : State c) :=
  ∃ rest, s.stages = x :: rest ∧ (x.finding.passes = false → rest = [])

theorem accepted (s : State c) (h : kept c x s) (y : Stage String P) (ys)
    (e : StageBound.accepted s.stages = y :: ys) : y = x := by
  obtain ⟨rest,eq,bad⟩ := h
  cases a : x.finding.passes with
  | false => simp [StageBound.accepted,eq,bad a,a] at e
  | true =>
    simp [StageBound.accepted,eq,a] at e
    exact e.1.symm

private theorem append (s b : State c) (h : kept c x s)
    (yes : s.stages.any (fun t => t.finding.passes) = true)
    (stage : Stage String P) (eq : b.stages = s.stages ++ [stage]) : kept c x b := by
  obtain ⟨rest,first,bad⟩ := h
  refine ⟨rest ++ [stage],by rw [eq,first]; rfl,?_⟩
  intro no
  simp [first,bad no,no] at yes

theorem next (s b : State c) (p : NextTransfer String P) (h : kept c x s)
    (ok : c.applyMove s p = .ok b) :
    kept c x b ∧ b.account.byPerformance = s.account.byPerformance := by
  have ne : s.stages.isEmpty = false := by obtain ⟨_,e,_⟩ := h; simp [e,List.isEmpty]
  simp only [Series.applyMove,ok_bind,err_bind,pure,Except.pure,ne,Bool.false_eq_true,if_false] at ok
  split at ok
  all_goals
    repeat' first | split at ok | contradiction
  all_goals
    obtain ⟨_,_,u⟩ := (bind_ok ..).mp ok
    split at u
    · cases u
      refine ⟨append c x s _ h ?_ _ rfl,rfl⟩
      simp_all
    obtain ⟨_,_,e⟩ := (bind_ok ..).mp u
    split at e
    · cases e
      refine ⟨append c x s _ h ?_ _ rfl,rfl⟩
      simp_all
    obtain ⟨_,act,eq⟩ := (bind_ok ..).mp e
    cases eq
    have cash := PaidBefore.acquisition _ _ _ _ act
    refine ⟨append c x s _ h ?_ _ rfl,cash⟩
    simp_all

theorem moves (ps : List (NextTransfer String P)) (s b : State c) (prior : kept c x s)
    (ok : List.forIn.loop (move c) ps s = .ok b) :
    kept c x b ∧ b.account.byPerformance = s.account.byPerformance := by
  induction ps generalizing s with
  | nil => cases ok; exact ⟨prior,rfl⟩
  | cons p ps ih =>
    cases h : c.applyMove s p with
    | error => simp [List.forIn.loop,move,h,bind,Except.bind] at ok
    | ok a =>
      rw [List.forIn.loop] at ok
      simp only [move,h,bind,Except.bind,pure,Except.pure] at ok
      have step := next c x s a p prior h
      obtain ⟨k,e⟩ := ih a step.1 ok
      exact ⟨k,e.trans step.2⟩

theorem rows (rs : List (Row String P I)) (s b : Cursor c) (prior : kept c x s.snd)
    (ok : List.forIn.loop (process c) rs s = .ok b) : kept c x b.snd := by
  induction rs generalizing s with
  | nil => cases ok; exact prior
  | cons r rs ih =>
    let _pair := s.fst.span (fun x => !r.time.before x.proposal.move.effective)
    rw [List.forIn.loop] at ok
    cases h : List.forIn.loop (move c) _pair.1 s.snd with
    | error =>
      dsimp only [_pair] at h
      simp [process,h,bind,Except.bind] at ok
    | ok a =>
      have valid := (moves c x _pair.1 _ _ prior h).1
      dsimp only [_pair] at h
      cases p : c.post a r with
      | error => simp [process,h,p,bind,Except.bind] at ok
      | ok next =>
        simp only [process,h,p,bind,Except.bind,pure,Except.pure] at ok
        have flow := SeriesFlow.post c a next r p
        have keep : kept c x next := by unfold kept; rw [flow.1]; exact valid
        exact ih ⟨_pair.2,next⟩ keep ok

end Obligations.Audit.FirstStage
