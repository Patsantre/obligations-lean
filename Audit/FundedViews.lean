import Audit.FundedCalendar
import Audit.DatedApplications

namespace Obligations.Audit.FundedViews
open ClaimTransfer ClaimTransfer.Defences Consistency NoticeJudgment
open Surety (Moment)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (a : Assessment (NoticeJudgment.History K P Unit) Unit)

def announced (v : AssignmentNoticeConsistency.History K P) :=
  let c := a.history.series
  v.original = c.base.claim.creditor ∧ v.last.notified = true ∧
  (∀ x ∈ v.suffix, x.notified = false) ∧
  ∃ state, c.lastMoveState a.cut = .ok state ∧
    NoticePaths.Path c a.cut state.stages (v.earlier ++ [v.last] ++ v.suffix)

def evidence (v : TransferredDefenceConsistency.History) :=
  originalNoticeLists a.history.series a.cut a.history.evidence = .ok (v.certain,v.candidates)

theorem included (v : TransferredDefenceConsistency.History) (h : evidence a v) :
    ∀ x ∈ v.certain, x ∈ v.candidates := by
  unfold evidence at h
  cases m : a.history.series.transfersAt a.cut with
  | error _ => simp [originalNoticeLists,m,Except.mapError,bind,Except.bind] at h
  | ok stages =>
    cases n : arrivals a.history.series stages a.history.evidence a.cut with
    | error _ => simp [originalNoticeLists,m,n,Except.mapError,bind,Except.bind] at h
    | ok stamps =>
      simp [originalNoticeLists,m,n,Except.mapError,bind,Except.bind,pure,Except.pure] at h
      rw [← h.1,← h.2]
      intro x hx
      obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem _ (List.mem_filter.mp mem).1

variable (o : NoticeDefences.Result K P)
theorem instruction (v : AssignmentNoticeConsistency.History K P) (h : announced a v)
    (ok : NoticeJudgment.model.admissible a) (w : Composition.Witness NoticeJudgment.model a o) :
    Composition.Witness AssignmentNoticeConsistency.model
      ⟨v,a.cut,a.knownThrough,()⟩ o.advice := by
  obtain ⟨old,last,silent,state,step,path⟩ := h
  obtain ⟨_,⟨x,one⟩,_⟩ := ok
  let c := a.history.series
  have xs : c.possibleAdviceAt a.cut = .ok [x] := by
    change c.adviceAt a.cut = .ok x at one
    cases e : c.possibleAdviceAt a.cut with
    | error _ => simp [Series.adviceAt,e,bind,Except.bind] at one
    | ok ys =>
      simp only [Series.adviceAt,e,bind,Except.bind,pure,Except.pure] at one
      split at one <;> cases one
      rfl
  have computed := xs
  simp only [Series.possibleAdviceAt,step,bind,Except.bind,c] at computed
  have chosen := (NoticePaths.exact_paths c a.cut state.stages [x] computed).2
    (NoticePaths.answer c (v.earlier ++ [v.last] ++ v.suffix))
  have mem := chosen.mpr ⟨_,path,rfl⟩
  have eq : o.advice = NoticePaths.answer c (v.earlier ++ [v.last] ++ v.suffix) :=
    w.2 () a.cut (.instruction _) ⟨_,xs,mem⟩
  obtain ⟨out,cert⟩ := AssignmentNoticeConsistency.notice_realizable
    (show Assessment (AssignmentNoticeConsistency.History K P) Unit from ⟨v,a.cut,a.knownThrough,()⟩)
    ⟨last,silent⟩
  have result : out = NoticePaths.answer c (v.earlier ++ [v.last] ++ v.suffix) := by
    apply Eq.symm
    refine cert.2 () () (.instruction (NoticePaths.answer c (v.earlier ++ [v.last] ++ v.suffix))) ?_
    change NoticePaths.answer c (v.earlier ++ [v.last] ++ v.suffix) =
      ((v.earlier ++ [v.last] ++ v.suffix).foldl Review.read
        ({advice := {notifiedPayee := v.original}} : Review K P)).advice
    rw [old]; rfl
  exact (result.trans eq.symm) ▸ cert

theorem timing (v : TransferredDefenceConsistency.History) (h : evidence a v)
    (w : Composition.Witness NoticeJudgment.model a o) :
    Composition.Witness TransferredDefenceConsistency.model
      ⟨v,a.cut,a.knownThrough,()⟩ (o.dates.admits v.arisen) := by
  obtain ⟨out,cert⟩ := TransferredDefenceConsistency.defence_realizable
    ⟨v,a.cut,a.knownThrough,()⟩ (included a v h)
  have eq : o.dates.admits v.arisen = out :=
    w.2 () v.arisen (.timing out) ⟨_,h,cert.2 () () (.answer _) rfl⟩
  exact eq.symm ▸ cert

end Obligations.Audit.FundedViews
