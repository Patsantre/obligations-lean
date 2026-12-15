import Audit.TraceSupport
import Audit.OpenPartsConsistency

namespace Obligations.Audit.StageFresh
open Discharge Setoff StageLinks ConfirmedCoverage CoverageMultiplicity
open Surety (Moment)
open Subsidiary (Portion)
variable {P : Type} [DecidableEq P]
variable (n : Notice P) (seen : Moment) (d : Duty String P)
variable {base : Book String P}

theorem bound (u left : Nat) (ys : List Portion) :
    prefixHits u left ys ≤ hits ys u := by
  induction ys generalizing left with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    have tail := ih (left - min left (y.hi-y.lo))
    rw [prefixHits]
    unfold hits at *
    cases h : y.has u <;> simp only [List.filter,h,if_true,if_false,Bool.false_eq_true,List.length_cons]
    · split
      · rename_i yes
        simp [Portion.has] at h yes
        omega
      omega
    split <;> omega

def Fresh (ms : List Match) :=
  ∀ u, Match.unitCount ms false u ≤ 1 ∧
    ∀ q ∈ closed d.case seen seen, q.has u = true → Match.unitCount ms false u = 0

theorem excluded (c : Delay.Case String P) (part : Portion) (ys : List Portion)
    (opened : c.openParts part seen seen = .ok ys) (u : Nat) (q : Portion)
    (mem : q ∈ closed c seen seen) (yes : q.has u = true) : hits ys u = 0 := by
  obtain ⟨e,m,ok,rfl⟩ := (member ..).mp mem
  exact OpenPartsConsistency.confirmed_unit_excluded c part seen seen .atEvent false
    ys u opened e m ok yes

theorem prior (w : Working base seen) (ok : linked n seen w)
    (found : w.book.findDuty n.passive.target = .ok d)
    (c : Delay.Case String P) (hist : w.book.history n.passive.target seen seen = .ok c)
    (u : Nat) (pos : 0 < Match.unitCount w.entries false u) :
    ∃ q ∈ closed c seen seen, q.has u = true := by
  unfold Match.unitCount at pos
  generalize eq : w.entries.filter _ = xs at pos
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨m,hit⟩ := List.mem_filter.mp (eq.symm ▸ List.Mem.head xs)
    obtain ⟨r,h,good⟩ := TraceSupport.posted n seen ok x m
    exact ⟨x.passivePart,(JournalRecords.confirmed w.book _ _ _ n.id d c found hist _ r h good).2,hit⟩

theorem step (s : Stage P) (same : s.notice = n) (decision : s.decision = seen)
    (w z : Working base seen) (ok : linked n seen w)
    (found : w.book.findDuty n.passive.target = .ok d)
    (start : Fresh seen d w.entries) (run : s.post w seen = .ok z) : Fresh seen d z.entries := by
  rcases growth seen s w z run with rfl | ⟨c,ys,left,hist,opened,_,count⟩
  · exact start
  rw [same,decision] at hist
  rw [decision] at opened
  intro u
  have cap : hits ys u ≤ 1 :=
    (OpenPartsConsistency.open_parts_exact c s.passive seen seen .atEvent false ys opened u).1
  have increment := bound u left ys
  obtain ⟨old,clean⟩ := start u
  rw [count]
  constructor
  · by_cases pos : 0 < Match.unitCount w.entries false u
    · obtain ⟨q,m,h⟩ := prior n seen d w ok found c hist u pos
      have zero := excluded seen c _ _ opened u q m h
      omega
    omega
  intro q m h
  have zero := excluded seen c _ _ opened u q (BookGrowth.preserve w.book _ d _ _ c found hist q m) h
  have initial := clean q m h
  omega

theorem chain (xs : List (Stage P)) (w z : Working base seen)
    (all : ∀ s ∈ xs, s.notice = n ∧ seen.before s.effective = false ∧ s.decision = seen)
    (found : base.findDuty n.passive.target = .ok d)
    (ok : linked n seen w) (start : Fresh seen d w.entries) (run : PostedInSequence seen xs w z) :
    Fresh seen d z.entries := by
  induction xs generalizing w with
  | nil => cases run; exact start
  | cons s xs ih =>
    obtain ⟨eq,date,decision⟩ := all s (.head _)
    obtain ⟨next,h,_,tail⟩ := run
    have duty : w.book.findDuty n.passive.target = .ok d := by rw [w.context]; exact found
    exact ih next (fun a m => all a (.tail _ m)) (post n seen s eq date decision w next ok h)
      (step n seen d s eq decision w next ok duty start h) tail

theorem reverse (xs : List Match) (u : Nat) :
    Match.unitCount xs.reverse false u = Match.unitCount xs false u := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have append (a b : List Match) (f : Match → Bool) :
        (a ++ b).filter f = a.filter f ++ b.filter f := by
      induction a with
      | nil => rfl
      | cons y ys h => cases e : f y <;> simp [List.filter,e,h]
    cases e : x.passivePart.has u <;> simp [Match.unitCount,List.reverse_cons,append,List.filter,e] at ih ⊢ <;> omega

theorem replay (xs : List (Stage P)) (b : Book String P) (o : Result P)
    (all : ∀ s ∈ xs, s.notice = n ∧ seen.before s.effective = false ∧ s.decision = seen)
    (found : o.book.findDuty n.passive.target = .ok d)
    (run : ReplayedInOrder b [n] seen xs o) : Fresh seen d o.entries := by
  obtain ⟨last,h,rfl⟩ := run
  change last.book.findDuty n.passive.target = .ok d at found
  rw [last.context] at found
  have fresh := chain n seen d xs _ last all found (by exact .start)
    (by intro u; exact ⟨Nat.zero_le _,fun _ _ _ => rfl⟩) h
  change Fresh seen d last.entries.reverse
  intro u
  simp only [reverse]
  exact fresh u

theorem journalBound (ms : List Match) (id : String) (u : Nat) :
    hits ((ms.filter (·.declaration == id)).map Match.passivePart) u ≤ Match.unitCount ms false u := by
  induction ms with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    cases a : m.declaration == id <;> cases b : m.passivePart.has u <;>
      simp [hits,Match.unitCount,List.filter,a,b] at ih ⊢ <;> omega

theorem intervals (ms : List Match) (id : String) (face : Nat) (ok : Fresh seen d ms) :
    let ps := (ms.filter (·.declaration == id)).map Match.passivePart
    JournalIntervals.disjoint face ps = true ∧
    JournalIntervals.separate face ps (closed d.case seen seen) = true := by
  intro ps
  constructor
  · exact (JournalIntervals.disjoint_iff ..).mpr (fun u _ => Nat.le_trans (journalBound ms id u) (ok u).1)
  apply List.all_eq_true.mpr
  intro p m
  apply List.all_eq_true.mpr
  intro q h
  apply (JournalIntervals.clear_iff ..).mpr
  intro u _ yes
  cases e : q.has u with
  | false => rfl
  | true =>
    have zero := Nat.le_trans (journalBound ms id u) (Nat.le_of_eq ((ok u).2 q h e))
    have positive : p ∈ ps.filter (·.has u) := List.mem_filter.mpr ⟨m,yes⟩
    change (ps.filter (·.has u)).length ≤ 0 at zero
    cases t : ps.filter (·.has u) <;> simp [t] at positive zero

end Obligations.Audit.StageFresh
