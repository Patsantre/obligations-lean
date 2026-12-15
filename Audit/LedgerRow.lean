import Audit.LedgerInsert

namespace Obligations.Audit.LedgerRow
open Discharge LedgerInsert
open Surety (Moment)
open Subsidiary (Portion)
open Damages (Issue)
variable {P : Type} [DecidableEq P]
variable (d : Duty String P) (k : Target String P) (t : Moment) (q : Portion)

def perf (x : Record String P) := x.ground matches .performance ..
def papers (b : Book String P) :=
  b.proofs.filter (fun p => p.target == k && !t.before p.issued)
def proved (x : Record String P) (p : Proof String P) :=
  (p.operation != x.id) = false ∧ (p.authenticAndRelevant.atTime t != some true) = false ∧
  (if p.kind == .receipt || p.kind == .endorsedOriginal then some true else x.ground.applies k t)
    = some true ∧ t.before x.when = false ∧ p.part = q

def direct (x : Record String P) :=
  Delay.together [x.ground.applies k t,x.happened.atTime t] = some true ∧
    t.before x.when = false ∧ d.range x.extent = .ok q

def effect (b : Book String P) (x : Record String P) :=
  direct d k t q x ∨ (perf x = true ∧ ∃ p ∈ (papers k t b).eraseDups, proved k t q x p)

theorem fail {α β : Type} (err : Issue String) (f : α → Except (Issue String) β) :
    (throw err >>= f) = .error err := rfl
theorem pureStep {α β : Type} (z : α) (f : α → Except (Issue String) β) :
    (pure z >>= f) = f z := rfl

theorem branch {A : Type} {p : Prop} [Decidable p] {x : A} (err : Issue String) (a : Except (Issue String) A)
    (h : (if p then .error err else a) = .ok x) : a = .ok x := by split at h <;> first | contradiction | exact h

theorem choose {A : Type} {p : Prop} [Decidable p] {x : A} (a b : Except (Issue String) A)
    (h : (if p then a else b) = .ok x) : (p ∧ a = .ok x) ∨ (¬p ∧ b = .ok x) := by split at h <;> simp_all

set_option maxHeartbeats 1000000 in
theorem read (b : Book String P) (rows : List (Record String P)) (x : Record String P)
    (c : Delay.Case String P) (same : c.schedule.ref = d.case.schedule.ref)
    (out) (run : d.readRow b k t rows x c same = .ok out) :
    recorded d.case.schedule.ref t q out.val.val ↔ recorded d.case.schedule.ref t q c ∨
      effect d k t q b x := by
  simp only [Duty.readRow,ForIn.forIn,List.forIn,fail,pureStep] at run
  by_cases conflict : rows.any (fun y => y.id == x.id && x != y) = true
  · simp only [conflict,if_true] at run
  rw [if_neg conflict] at run
  split at run
  · contradiction
  rename_i p range
  have run := branch _ _ run
  split at run
  · contradiction
  rename_i z h
  have eq := inserted _ _ q (HistoryFrom.start c t) z _ _ _ _ _ same h
  rcases choose _ _ run with ⟨active,run⟩|⟨inactive,run⟩
  · have active : perf x = true := by unfold perf; cases h : x.ground <;> rw [h] at active <;> exact active
    obtain ⟨last,hloop,tail⟩ := (LedgerInsert.seq ..).mp run
    cases tail
    have result := LedgerInsert.loop (fun s : HistoryFrom z.val t =>
      recorded d.case.schedule.ref t q s.val) (proved k t q x) _ _ _ last (by
        intro a _m s y step
        rcases choose _ _ step with ⟨off,skip⟩|⟨op,one⟩
        · cases skip
          exact ⟨s,rfl,by simp only [proved,off,Bool.true_eq_false,false_and,or_false]⟩
        have two := branch _ _ (branch _ _ (branch _ _ one))
        rcases choose _ _ two with ⟨unknown,skip⟩|⟨known,three⟩
        · cases skip
          exact ⟨s,rfl,by simp only [proved,unknown,Bool.true_eq_false,false_and,and_false,or_false]⟩
        have four := branch _ _ three
        have frame : s.val.schedule.ref = d.case.schedule.ref := by
          rw [s.property.2]
          change z.val.schedule.ref = _
          rw [z.property.2]
          exact same
        have hit : (a.operation != x.id) = false := Bool.eq_false_iff.mpr op
        have sure : (a.authenticAndRelevant.atTime t != some true) = false := Bool.eq_false_iff.mpr known
        rcases choose _ _ four with ⟨_ack,write⟩|⟨_ack,write⟩
        · have isPerf : ∃ a b, x.ground = .performance a b := by
            unfold perf at active
            cases hg : x.ground <;> rw [hg] at active <;> first | contradiction | exact ⟨_,_,rfl⟩
          obtain ⟨a₁,a₂,hg⟩ := isPerf
          simp only [hg] at write
          have write := branch _ _ write
          obtain ⟨v,ins,endStep⟩ := (LedgerInsert.seq ..).mp write
          cases endStep
          exact ⟨v,rfl,by simp only [proved,hit,sure,true_and,hg]; exact inserted _ _ _ _ _ _ _ _ _ _ frame ins⟩
        · obtain ⟨v,ins,endStep⟩ := (LedgerInsert.seq ..).mp write
          cases endStep
          exact ⟨v,rfl,by simp only [proved,hit,sure,true_and]; exact inserted _ _ _ _ _ _ _ _ _ _ frame ins⟩) hloop
    dsimp only at result
    change recorded d.case.schedule.ref t q last.val ↔ _
    rw [result]
    change (recorded d.case.schedule.ref t q z.val ∨ _) ↔ _
    rw [eq]
    simp only [effect,direct,active,papers,range,Except.ok.injEq,true_and,or_assoc]
    rfl
  · have inactive : ¬ perf x = true := by unfold perf; cases h : x.ground <;> rw [h] at inactive <;> exact inactive
    cases run
    change recorded d.case.schedule.ref t q z.val ↔ _
    rw [eq]
    simp only [effect,direct,inactive,range,Except.ok.injEq,false_and,or_false]
    rfl

end Obligations.Audit.LedgerRow
