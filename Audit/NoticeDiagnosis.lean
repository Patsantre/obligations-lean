import Audit.NoticeHistory

namespace Obligations.Audit.NoticeDiagnosis
open ClaimTransfer ClaimTransfer.Defences NoticeCalendar NoticeScenarios NoticeCopies
open Surety (Moment)
variable {D K P I : Type} [DecidableEq D] [DecidableEq K] [DecidableEq P] [DecidableEq I]

inductive Question (P : Type) where
  | payee (who : P)
  | timing (ground : Moment) (admitted : Bool)

structure Observation (P : Type) where
  cut : Moment
  question : Question P

inductive Answer where
  | outside
  | gap (reason : Problem)
  | determined (agrees : Bool)
  deriving DecidableEq

def compareResult (q : Question P) (o : NoticeDefences.Result K P) : Answer :=
  match q with
  | .payee who => .determined (o.advice.notifiedPayee == who)
  | .timing g expected =>
    match o.dates.admits g with
    | .error e => .gap e
    | .ok b => .determined (b == expected)

def probe (q : Observation P) : Probe K P :=
  ⟨q.cut,fun o => decide (compareResult q.question o = .determined true)⟩

variable (f : Case D K P I) (days : List Moment) (qs : List (Observation P))

def inspect (last : List (Notice K P)) (q : Observation P) : Answer :=
  if f.through.before q.cut then .outside
  else match evaluate f last q.cut with
    | .error e => .gap e
    | .ok o => compareResult q.question o

theorem agrees (last : List (Notice K P)) (q : Observation P) :
    inspect f last q = .determined true ↔ Fits f last (probe q) := by
  rw [← test_exact]
  cases time : f.through.before q.cut <;> cases h : evaluate f last q.cut <;>
    simp [inspect,probe,test,h,time,Except.toOption,Option.any]

def rows (last : List (Notice K P)) := qs.map (inspect f last)

inductive Verdict where
  | wrongFile
  | inconsistentCopies
  | compatible
  | unresolved
  | incompatible
  deriving DecidableEq

def diagnose : Verdict :=
  if f.series.base.notices ≠ f.copies.map Prod.snd then .wrongFile
  else if !EvidenceCopies.check (f.copies.map encode) then .inconsistentCopies
  else
    let candidates := scenarios f.through days (letters f.copies)
    if candidates.any (fun last => (rows f qs last).all fun r => decide (r = .determined true)) then
      .compatible
    else if candidates.any (fun last => decide (.determined false ∉ rows f qs last)) then
      .unresolved
    else .incompatible

def Success := ∃ last, Resolves f.through days (letters f.copies) last ∧
  ∀ q ∈ qs, Fits f last (probe q)

def Refuted := ∀ last, Resolves f.through days (letters f.copies) last →
  ∃ q ∈ qs, inspect f last q = .determined false

theorem classify (ok : Clean f) :
    (diagnose f days qs = .compatible ↔ Success f days qs) ∧
    (diagnose f days qs = .incompatible ↔ Refuted f days qs) ∧
    (diagnose f days qs = .unresolved ↔ ¬ Success f days qs ∧ ¬ Refuted f days qs) := by
  let cs := scenarios f.through days (letters f.copies)
  have yes : cs.any (fun last => (rows f qs last).all fun r => decide (r = .determined true)) = true ↔
      Success f days qs := by
    simp [cs,rows,List.any_eq_true,List.all_eq_true,NoticeScenarios.exact,Success,agrees]
  have no : cs.any (fun last => decide (.determined false ∉ rows f qs last)) = true ↔
      ¬ Refuted f days qs := by
    simp [cs,rows,List.any_eq_true,List.mem_map,NoticeScenarios.exact,Refuted,Classical.not_forall]
  have excl (a : Success f days qs) (b : Refuted f days qs) : False := by
    obtain ⟨last,h,good⟩ := a
    obtain ⟨q,m,e⟩ := b last h
    rw [(agrees ..).mpr (good q m)] at e
    contradiction
  simp only [diagnose,ok.1,ne_eq,not_true_eq_false,if_false,(EvidenceCopies.check_exact _).mpr ok.2,
    Bool.not_true,Bool.false_eq_true]
  dsimp [cs] at yes no
  by_cases a : Success f days qs
  · simp only [if_pos (yes.mpr a)]
    simp [a]; exact excl a
  have negative := mt yes.mp a
  by_cases b : Refuted f days qs
  · have missing := mt no.mp (fun h => h b)
    simp only [if_neg negative,if_neg missing]
    simp [a,b]
  · simp only [if_neg negative,if_pos (no.mpr b)]
    simp [a,b]

theorem search_exact :
    diagnose f days qs = .compatible ↔
      ∃ xs last, search f days (qs.map probe) = some xs ∧ last ∈ xs := by
  constructor
  · intro yes
    have clean : Clean f := by
      unfold diagnose at yes
      split at yes
      · contradiction
      rename_i same
      split at yes
      · contradiction
      rename_i good
      exact ⟨Classical.byContradiction same,(EvidenceCopies.check_exact _).mp (by simpa using good)⟩
    obtain ⟨last,h,all⟩ := (classify f days qs clean).1.mp yes
    obtain ⟨xs,run,hit⟩ := (result f days (qs.map probe) last).mpr
      ⟨clean,h,by simpa using all⟩
    exact ⟨xs,last,run,hit⟩
  · rintro ⟨xs,last,run,hit⟩
    obtain ⟨clean,r,all⟩ := (result f days (qs.map probe) last).mp ⟨xs,run,hit⟩
    exact (classify f days qs clean).1.mpr
      ⟨last,r,fun q h => all (probe q) (List.mem_map.mpr ⟨q,h,rfl⟩)⟩

end Obligations.Audit.NoticeDiagnosis
