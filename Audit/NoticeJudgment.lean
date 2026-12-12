import Audit.NoticeScenarios

namespace Obligations.Audit.NoticeJudgment
open ClaimTransfer ClaimTransfer.Defences Consistency NoticeDefences NoticeScenarios
open Surety (Moment)
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]

structure History (K P I : Type) where
  series : Series K P I
  evidence : Record K P

inductive Finding (K P : Type) where
  | instruction (a : Advice K P)
  | timing (v : Except Problem Bool)

def model : Model (History K P I) Unit Unit Moment (Finding K P) (Result K P) where
  admissible a :=
    a.knownThrough.before a.cut = false ∧
    (∃ x, a.history.series.adviceAt a.cut = .ok x) ∧
    (∃ ls, originalNoticeLists a.history.series a.cut a.history.evidence = .ok ls)
  possible a o := Supported a.history.series a.cut a.history.evidence o
  derives a _ g f := match f with
    | .instruction v => ∃ xs, a.history.series.possibleAdviceAt a.cut = .ok xs ∧ v ∈ xs
    | .timing v => ∃ ls, originalNoticeLists a.history.series a.cut a.history.evidence = .ok ls ∧
        (NoticeDates.mk (firstNotice ls.1) (firstNotice ls.2)).admits g = v
  satisfies o g f := match f with
    | .instruction v => o.advice = v
    | .timing v => o.dates.admits g = v
  gap a g := a.history.series.adviceAt a.cut = .error .noticeEvidence ∨
    (originalNoticeDates a.history.series a.cut a.history.evidence).bind
      (fun d => d.admits g) = .error .delivery

theorem witness (a : Assessment (History K P I) Unit) (o : Result K P)
    (clock : a.knownThrough.before a.cut = false)
    (read : NoticeDefences.assess a.history.series a.cut a.history.evidence = .ok o) :
    model.admissible a ∧ Composition.Witness model a o := by
  have certificate := joint _ _ _ _ read
  cases one : a.history.series.adviceAt a.cut with
  | error _ => simp [NoticeDefences.assess,one,Except.mapError,bind,Except.bind] at read
  | ok x =>
    rw [NoticeDefences.assess,← noticeLists_dates] at read
    cases e : originalNoticeLists a.history.series a.cut a.history.evidence with
    | error _ => simp [one,e,Except.mapError,Except.map,bind,Except.bind] at read
    | ok ls =>
      simp [one,e,Except.mapError,Except.map,bind,Except.bind,pure,Except.pure] at read
      subst o
      have valid : model.admissible a :=
        ⟨clock,⟨_,one⟩,⟨_,e⟩⟩
      refine ⟨valid,certificate,?_⟩
      intro _ g f h
      cases f with
      | instruction v =>
        obtain ⟨xs,run,mem⟩ := h
        simp only [Series.adviceAt,run,bind,Except.bind,pure,Except.pure] at one
        split at one <;> cases one
        simp at mem
        exact mem.symm
      | timing v =>
        obtain ⟨ys,r,answer⟩ := h
        cases Except.ok.inj (e.symm.trans r)
        exact answer

theorem jointly_realizable : JointlyRealizable (model (K := K) (P := P) (I := I)) := by
  intro a valid
  obtain ⟨clock,⟨x,one⟩,⟨ls,read⟩⟩ := valid
  let d := NoticeDates.mk (firstNotice ls.1) (firstNotice ls.2)
  have dates : originalNoticeDates a.history.series a.cut a.history.evidence = .ok d := by
    rw [← noticeLists_dates,read]
    rfl
  have result : NoticeDefences.assess a.history.series a.cut a.history.evidence = .ok ⟨x,d⟩ := by
    simp [NoticeDefences.assess,one,dates,Except.mapError,bind,Except.bind,pure,Except.pure]
  exact ⟨_,(witness a _ clock result).2⟩

theorem scenario (c : Series K P I) (t : Moment) (file : Record K P) (days : List Moment)
    (ns : List (Notice K P)) (o : Result K P) (hit : (ns,.ok o) ∈ scan c t file days) :
    let a : Assessment (History K P I) Unit := ⟨⟨replaceLetters c ns,file⟩,t,t,()⟩
    model.admissible a ∧ Composition.Witness model a o := by
  intro a
  obtain ⟨_,read⟩ := (scan_exact ..).mp hit
  change NoticeDefences.assess a.history.series a.cut a.history.evidence = .ok o at read
  exact witness a o (by simp [Surety.Moment.before]) read

end Obligations.Audit.NoticeJudgment
