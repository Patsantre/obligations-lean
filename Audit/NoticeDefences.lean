import Audit.NoticePaths

namespace Obligations.Audit.NoticeDefences
open ClaimTransfer ClaimTransfer.Defences Consistency
open Surety (Moment)
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]

theorem paragraph :
    Paragraphs.Specializes TransferredDefenceConsistency.model
      (Paragraphs.entry ⟨.succession,4⟩).statement := by exact .direct

structure Result (K P : Type) where
  advice : Advice K P
  dates : NoticeDates

variable (c : Series K P I) (t : Moment) (file : Record K P)

/-- Проекция одной выписки. Неоднозначные указания и ошибки сохраняются. -/
def assess : Except Problem (Result K P) := do
  let a ← (c.adviceAt t).mapError Problem.transfer
  let d ← originalNoticeDates c t file
  return ⟨a,d⟩

def Supported (o : Result K P) :=
  ∃ stages rows fixed candidates,
    c.transfersAt t = .ok (stages.filter fun s => s.finding.passes) ∧
    NoticePaths.Path c t stages rows ∧ NoticePaths.Certified c t rows o.advice ∧
    originalNoticeDates c t file = .ok o.dates ∧
    o.dates.certain = firstNotice fixed ∧ o.dates.earliestPossible = firstNotice candidates ∧
    (∀ d ∈ fixed, d ∈ candidates) ∧
    ∀ g, Composition.Witness TransferredDefenceConsistency.model
      ⟨⟨g,fixed,candidates⟩,t,t,()⟩ (o.dates.admits g)

theorem joint (o : Result K P) (ok : assess c t file = .ok o) : Supported c t file o := by
  cases a : c.adviceAt t with
  | error _ => simp [assess,a,Except.mapError,bind,Except.bind] at ok
  | ok advice =>
    cases d : originalNoticeDates c t file with
    | error _ => simp [assess,a,d,Except.mapError,bind,Except.bind] at ok
    | ok dates =>
      simp [assess,a,d,Except.mapError,bind,Except.bind,pure,Except.pure] at ok
      subst o
      have singleton : c.possibleAdviceAt t = .ok [advice] := by
        cases e : c.possibleAdviceAt t with
        | error _ => simp [Series.adviceAt,e,bind,Except.bind] at a
        | ok xs =>
          simp only [Series.adviceAt,e,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw,Except.error] at a
          split at a <;> cases a
          rfl
      obtain ⟨stages,links,_,mem⟩ := NoticePaths.history c t _ singleton
      obtain ⟨rows,path,cert⟩ := (mem advice).mp (.head _)
      obtain ⟨fixed,candidates,sub,l,r⟩ := originalDatesWitness c t file dates d
      refine ⟨stages,rows,fixed,candidates,links,path,cert,d,l,r,sub,?_⟩
      intro g
      let v : Assessment TransferredDefenceConsistency.History Unit :=
        ⟨⟨g,fixed,candidates⟩,t,t,()⟩
      obtain ⟨out,w⟩ := TransferredDefenceConsistency.defence_realizable v sub
      have eq : dates = ⟨firstNotice fixed,firstNotice candidates⟩ := by
        cases dates; simp_all
      have same : dates.admits g = out := by
        rw [eq]
        exact w.2 () () (.answer _) rfl
      exact same.symm ▸ w

end Obligations.Audit.NoticeDefences
