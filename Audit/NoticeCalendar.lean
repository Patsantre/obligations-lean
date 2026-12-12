import Audit.NoticeRestriction
import Audit.FiniteOutcomes

namespace Obligations.Audit.NoticeCalendar
open ClaimTransfer ClaimTransfer.Defences Consistency NoticeDefences NoticeScenarios
open NoticeCopies NoticeRestriction
open Surety (Moment)
variable {D K P I J : Type} [DecidableEq D] [DecidableEq K] [DecidableEq P] [DecidableEq I]

theorem deterministic (a : Assessment (NoticeJudgment.History K P I) Unit) (o : Result K P)
    (ok : NoticeJudgment.model.admissible a)
    (w : Composition.Witness NoticeJudgment.model a o) :
    NoticeDefences.assess a.history.series a.cut a.history.evidence = .ok o := by
  obtain ⟨_,⟨x,one⟩,_⟩ := ok
  obtain ⟨_,_,_,_,_,_,_,dates,_⟩ := w.1
  have singleton : a.history.series.possibleAdviceAt a.cut = .ok [x] := by
    cases e : a.history.series.possibleAdviceAt a.cut with
    | error _ => simp [Series.adviceAt,e,bind,Except.bind] at one
    | ok xs =>
      simp only [Series.adviceAt,e,bind,Except.bind,pure,Except.pure] at one
      split at one <;> cases one
      rfl
  have advice : o.advice = x := w.2 () a.cut (.instruction x) ⟨_,singleton,.head _⟩
  rw [← advice] at one
  simp [NoticeDefences.assess,one,dates,Except.mapError,bind,Except.bind,pure,Except.pure]

structure Probe (K P : Type) where
  cut : Moment
  accepts : Result K P → Bool

structure Case (D K P I : Type) where
  copies : List (Copy D K P)
  series : Series K P I
  evidence : Record K P
  through : Moment

variable (f : Case D K P I) (days : List Moment)

def Clean := f.series.base.notices = f.copies.map Prod.snd ∧
  EvidenceCopies.Coherent (f.copies.map encode)

def current (last : List (Notice K P)) (t : Moment) :=
  restrict t (letters f.copies) last

def atDate (last : List (Notice K P)) (t : Moment) :
    Assessment (NoticeJudgment.History K P I) Unit :=
  ⟨⟨replaceLetters f.series (current f last t),f.evidence⟩,t,f.through,()⟩

def Fits (last : List (Notice K P)) (q : Probe K P) :=
  let a := atDate f last q.cut
  NoticeJudgment.model.admissible a ∧
    ∃ o, Composition.Witness NoticeJudgment.model a o ∧ q.accepts o = true

def evaluate (last : List (Notice K P)) (t : Moment) :=
  NoticeDefences.assess (replaceLetters f.series (current f last t)) t f.evidence

def test (last : List (Notice K P)) (q : Probe K P) :=
  !f.through.before q.cut && (evaluate f last q.cut).toOption.any q.accepts

theorem test_exact (last : List (Notice K P)) (q : Probe K P) :
    test f last q = true ↔ Fits f last q := by
  let a := atDate f last q.cut
  constructor
  · intro yes
    obtain ⟨clock,hit⟩ := Bool.and_eq_true _ _ |>.mp yes
    have le : f.through.before q.cut = false := by simpa using clock
    cases h : evaluate f last q.cut with
    | error _ => simp [h,Except.toOption,Option.any] at hit
    | ok o =>
      obtain ⟨ok,w⟩ := NoticeJudgment.witness a o le h
      exact ⟨ok,o,w,by simpa [h,Except.toOption,Option.any] using hit⟩
  · rintro ⟨ok,o,w,accepted⟩
    have read : evaluate f last q.cut = .ok o := deterministic a o ok w
    have le : f.through.before q.cut = false := ok.1
    simp [test,read,le,Except.toOption,Option.any,accepted]

def search (qs : List (Probe K P)) :=
  if f.series.base.notices = f.copies.map Prod.snd then
    (prepare f.copies).map fun ns =>
      (scenarios f.through days ns).filter fun last => qs.all (test f last)
  else none

theorem result (qs : List (Probe K P)) (last : List (Notice K P)) :
    (∃ xs, search f days qs = some xs ∧ last ∈ xs) ↔
      Clean f ∧ Resolves f.through days (letters f.copies) last ∧ ∀ q ∈ qs, Fits f last q := by
  unfold search prepare Clean
  by_cases same : f.series.base.notices = f.copies.map Prod.snd
  · by_cases ok : EvidenceCopies.Coherent (f.copies.map encode) <;>
      simp [same,EvidenceCopies.check_exact,ok,List.mem_filter,NoticeScenarios.exact,
        List.all_eq_true,test_exact]
  · simp [same]

theorem all_dates (qs : List (Probe K P)) (last : List (Notice K P)) :
    (∃ stamps xs, search f stamps qs = some xs ∧ last ∈ xs) ↔
      Clean f ∧ Completion f.through (letters f.copies) last ∧ ∀ q ∈ qs, Fits f last q := by
  constructor
  · rintro ⟨stamps,h⟩
    obtain ⟨ok,r,all⟩ := (result f stamps qs last).mp h
    exact ⟨ok,completion _ _ _ _ r,all⟩
  · rintro ⟨ok,h,all⟩
    obtain ⟨stamps,r⟩ := finite_support _ _ _ h
    exact ⟨stamps,(result ..).mpr ⟨ok,r,all⟩⟩

theorem cutoff (qs : List (Probe K P)) (last : List (Notice K P))
    (ok : ∃ xs, search f days qs = some xs ∧ last ∈ xs)
    (q : Probe K P) (hq : q ∈ qs) :
    ∃ out o, NoticeCopies.run f.copies f.series q.cut f.evidence days = some out ∧
      (current f last q.cut,.ok o) ∈ out ∧ q.accepts o = true ∧
      Composition.Witness NoticeJudgment.model (atDate f last q.cut) o := by
  obtain ⟨⟨same,clean⟩,resolved,all⟩ := (result ..).mp ok
  obtain ⟨valid,o,w,yes⟩ := all q hq
  have read := deterministic _ _ valid w
  refine ⟨_,o,(NoticeCopies.run_exact ..).mpr ⟨same,clean,rfl⟩,?_,yes,w⟩
  apply (scan_exact ..).mpr
  exact ⟨projected _ _ _ _ _ resolved,read⟩

theorem single_date (q : Probe K P) (ns : List (Notice K P)) :
    (∃ last xs, search f days [q] = some xs ∧ last ∈ xs ∧ current f last q.cut = ns) ↔
      f.through.before q.cut = false ∧
      ∃ out o, NoticeCopies.run f.copies f.series q.cut f.evidence days = some out ∧
        (ns,.ok o) ∈ out ∧ q.accepts o = true := by
  constructor
  · rintro ⟨last,xs,run,hit,rfl⟩
    have ok := (result f days [q] last).mp ⟨xs,run,hit⟩
    obtain ⟨out,o,h,m,yes,_⟩ := cutoff f days [q] last ⟨xs,run,hit⟩ q (.head _)
    exact ⟨(ok.2.2 q (.head _)).1.1,out,o,h,m,yes⟩
  · rintro ⟨le,out,o,run,hit,yes⟩
    obtain ⟨same,clean,rfl⟩ := (NoticeCopies.run_exact ..).mp run
    obtain ⟨r,read⟩ := (scan_exact ..).mp hit
    change Resolves q.cut days (letters f.copies) ns at r
    have eq : current f ns q.cut = ns := fixed _ _ _ _ r
    have valid : Fits f ns q := by
      have h : evaluate f ns q.cut = .ok o := by rw [evaluate,eq]; exact read
      obtain ⟨ok,w⟩ := NoticeJudgment.witness (atDate f ns q.cut) o le h
      exact ⟨ok,o,w,yes⟩
    obtain ⟨xs,a,b⟩ := (result f days [q] ns).mpr
      ⟨⟨same,clean⟩,extend _ _ _ _ _ r le,by simpa using valid⟩
    exact ⟨ns,xs,a,b,eq⟩

theorem bounded (clean : Clean f) (probes : J → Probe K P) :
    (∃ last, Resolves f.through days (letters f.copies) last ∧ ∀ j, Fits f last (probes j)) ↔
      ∀ js : List J, js.length ≤ (scenarios f.through days (letters f.copies)).length →
        ∃ xs last, search f days (js.map probes) = some xs ∧ last ∈ xs := by
  constructor
  · rintro ⟨last,r,all⟩ js _
    have hits : ∀ q ∈ js.map probes, Fits f last q := by
      intro q h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact all j
    obtain ⟨xs,h,m⟩ := (result ..).mpr ⟨clean,r,hits⟩
    exact ⟨xs,last,h,m⟩
  · intro testAll
    apply Classical.byContradiction
    intro no
    let candidates := scenarios f.through days (letters f.copies)
    have bad : ¬ ∃ last ∈ candidates, ∀ j, Fits f last (probes j) :=
      fun ⟨last,m,all⟩ => no ⟨last,(NoticeScenarios.exact ..).mp m,all⟩
    obtain ⟨js,small,fail⟩ := (finite_outcome_conflict candidates
      (fun last j => Fits f last (probes j))).mp bad
    obtain ⟨xs,last,run,hit⟩ := testAll js small
    obtain ⟨_,r,all⟩ := (result f days (js.map probes) last).mp ⟨xs,run,hit⟩
    obtain ⟨j,hj,wrong⟩ := fail last ((NoticeScenarios.exact ..).mpr r)
    exact wrong (all _ (List.mem_map.mpr ⟨j,hj,rfl⟩))

end Obligations.Audit.NoticeCalendar
