import Audit.TurnoverCalendar

namespace Obligations.Audit.TurnoverRange
open ClaimTransfer Bargain AssignmentTurnoverConsistency PairTurnover
open Surety (Moment)
variable {D K P I : Type} [DecidableEq D] [DecidableEq K] [DecidableEq P] [DecidableEq I]
variable {face : Nat} (f : File K P I) (s : ChainState K P face) (ev : List (Attribution K P)) (known : Moment)

def attainable (cash : Nat) :=
  PossibleBalance f.collectionRule (facts f s ev known).classified (slice f s).atOld cash

def answer (cash : Nat) (o : Turnover) : Option Bool :=
  if cash < o.least ∨ o.most < cash then some false
  else if o.least = o.most then some true else none

theorem bounds (o : Turnover) (ok : compute f s ev known = .ok o) :
    o.least ≤ o.most ∧ ∀ n, attainable f s ev known n ↔ o.least ≤ n ∧ n ≤ o.most := by
  obtain ⟨h,w⟩ := (PairTurnover.exact (A := Unit) f s ev known known o).mp ok
  obtain ⟨out,run,range⟩ := turnover_exact_range (facts f s ev known) known h
  rw [projection] at ok
  have eq := Except.ok.inj (ok.symm.trans run)
  subst out
  exact ⟨w.1.2.2.2,range⟩

theorem verdict (o : Turnover) (ok : compute f s ev known = .ok o) (cash : Nat) :
    let possible := attainable f s ev known
    (answer cash o = some false ↔ ¬ possible cash) ∧
    (answer cash o = some true ↔ possible cash ∧ ∀ n, possible n → n = cash) ∧
    (answer cash o = none ↔ possible cash ∧ ∃ n, possible n ∧ n ≠ cash) := by
  obtain ⟨order,all⟩ := bounds f s ev known o ok
  simp only [all,answer]
  split
  · simp only [Option.some.injEq,Bool.false_eq_true]
    constructor
    · exact ⟨fun _ => by omega,fun _ => trivial⟩
    · exact ⟨⟨fun h => h.elim,fun h => by omega⟩,⟨fun h => h.elim,fun h => by omega⟩⟩
  · split
    · simp only [Option.some.injEq,Bool.true_eq_false]
      refine ⟨⟨fun h => h.elim,fun h => by omega⟩,⟨fun _ => ⟨by omega,fun n _ => by omega⟩,fun _ => trivial⟩,?_⟩
      constructor
      · intro h; contradiction
      rintro ⟨_,n,_,_⟩
      omega
    · have diff : ∃ n, (o.least ≤ n ∧ n ≤ o.most) ∧ n ≠ cash := by
        by_cases e : o.least = cash
        · exact ⟨o.most,by omega⟩
        · exact ⟨o.least,by omega⟩
      obtain ⟨n,h,ne⟩ := diff
      simp only
      exact ⟨⟨fun h => h.elim,fun h => by omega⟩,⟨fun h => h.elim,fun z => ne (z.2 n h)⟩,
        ⟨fun _ => ⟨by omega,n,h,ne⟩,fun _ => trivial⟩⟩

open TurnoverCalendar NoticeCalendar NoticeDiagnosis NoticeCopies NoticeScenarios

variable (c : Case D K P I) (qs : List (Observation P)) (t : Moment) (cash : Nat)

def determined : Test c := ⟨t,fun _ o => answer cash o⟩

def feasible : Test c := ⟨t,fun _ o => some (decide (o.least ≤ cash ∧ cash ≤ o.most))⟩

theorem joint (clean : Clean c) (A : Type) :
    TurnoverCalendar.search c ev qs [feasible c t cash] = .compatible ↔
      ∃ xs, Completion c.through (letters c.copies) xs ∧
        (∀ q ∈ qs, Fits c xs (probe q)) ∧ c.through.before t = false ∧
        ∃ state out, ledger c xs t = .ok state ∧
          Certified c.series.base state ev c.through A t out ∧
          attainable c.series.base state ev c.through cash := by
  rw [(TurnoverCalendar.exact c ev qs [feasible c t cash] A clean).1]
  constructor
  · rintro ⟨xs,h,ok,tests⟩
    obtain ⟨time,state,out,run,cert,hit⟩ := tests _ (.head _)
    have range := (bounds c.series.base state ev c.through out
      ((PairTurnover.exact ..).mpr cert)).2 cash
    exact ⟨xs,h,ok,time,state,out,run,cert,range.mpr (of_decide_eq_true (Option.some.inj hit))⟩
  · rintro ⟨xs,h,ok,time,state,out,run,cert,att⟩
    refine ⟨xs,h,ok,?_⟩
    intro q m
    cases m with
    | tail _ impossible => cases impossible
    | head =>
      have range := (bounds c.series.base state ev c.through out
        ((PairTurnover.exact ..).mpr cert)).2 cash
      exact ⟨time,state,out,run,cert,congrArg some (decide_eq_true (range.mp att))⟩

end Obligations.Audit.TurnoverRange
