import Audit.LedgerRows

namespace Obligations.Audit.LedgerPacts
open Discharge LedgerInsert LedgerRow
open Surety (Moment)
open Subsidiary (Portion)
open Damages (Issue)
variable {P : Type} [DecidableEq P]
variable (d : Duty String P) (k : Target String P) (t : Moment) (q : Portion)

def legs (p : Pact String P) := p.legs.eraseDups.filter (·.target == k)
def legEffect (p : Pact String P) (l : Leg String P) :=
  p.binding t = some true ∧ t.before p.effective = false ∧ d.range l.extent = .ok q
def agreed (p : Pact String P) := ∃ l ∈ legs k p, legEffect d t q p l
def arrangements (b : Book String P) := (b.pacts.filter (fun p => !t.before p.effective)).eraseDups
def selected (b : Book String P) :=
  (b.records.filter (fun r => r.target == k && !t.before r.when)).eraseDups

def explains (b : Book String P) :=
  recorded d.case.schedule.ref t q d.case ∨
    (∃ x ∈ selected k t b, effect d k t q b x) ∨ ∃ p ∈ arrangements t b, agreed d k t q p

theorem okStep {α β : Type} (z : α) (f : α → Except (Issue String) β) :
    (Except.ok z >>= f) = f z := rfl

theorem unmap {A B : Type} (x : Except (Issue String) A) (f : A → B) (y : B)
    (h : x.map f = .ok y) : ∃ z, x = .ok z ∧ f z = y := by
  cases x <;> simp [Except.map] at h ⊢
  exact h

set_option maxHeartbeats 1500000 in
theorem history (b : Book String P) (c : Delay.Case String P)
    (found : b.findDuty k = .ok d) (read : b.history k t t = .ok c) :
    recorded d.case.schedule.ref t q c ↔ explains d k t q b := by
  have clock : t.before t = false := by simp [Moment.before]
  simp only [Book.history,found,okStep,Duty.readHistory,Duty.readRecordedHistory,ForIn.forIn,
    List.forIn,clock,Bool.false_eq_true,if_false,fail,pureStep] at read
  cases g : d.case.schedule.completeThrough.before t <;>
    simp only [g,if_true,Bool.false_eq_true,if_false,fail,pureStep] at read
  all_goals first | contradiction | skip
  generalize eq : Duty.readRows d b k t _ _ _ _ _ = v at read
  cases v with
  | error => contradiction
  | ok r =>
    have old := LedgerRows.read d k t q b _ _ _ _ _ _ eq
    simp only [okStep] at read
    obtain ⟨_,u,rfl⟩ := unmap _ _ _ read
    obtain ⟨_,v,rfl⟩ := unmap _ _ _ u
    obtain ⟨z,h,finish⟩ := (LedgerInsert.seq ..).mp v
    cases finish
    have all := LedgerInsert.loop (fun s : HistoryFrom r.val.val t =>
        recorded d.case.schedule.ref t q s.val) (agreed d k t q) _ _ _ z (by
          intro p _ s y step
          rcases choose _ _ step with ⟨skip,ret⟩|⟨_,next⟩
          · cases ret
            have empty : legs k p = [] := by
              change (legs k p).isEmpty = true at skip
              cases g : legs k p <;> simp [g,List.isEmpty] at skip ⊢
            exact ⟨s,rfl,by simp [agreed,empty]⟩
          rcases choose _ _ (branch _ _ next) with ⟨no,ret⟩|⟨_,validate⟩
          · cases ret
            have neg : p.binding t = some false := by simpa using no
            exact ⟨s,rfl,by simp [agreed,legEffect,neg]⟩
          obtain ⟨_,_,go⟩ := (LedgerInsert.seq ..).mp validate
          obtain ⟨last,hlegs,ret⟩ := (LedgerInsert.seq ..).mp go
          cases ret
          refine ⟨last,rfl,?_⟩
          refine LedgerInsert.loop (fun w : HistoryFrom r.val.val t =>
            recorded d.case.schedule.ref t q w.val) (legEffect d t q p) _ _ s last ?_ hlegs
          intro l _ w endStep write
          obtain ⟨part,range,rest⟩ := (LedgerInsert.seq ..).mp write
          obtain ⟨a,ins,ret⟩ := (LedgerInsert.seq ..).mp rest
          cases ret
          have frame : w.val.schedule.ref = d.case.schedule.ref := by
            rw [w.property.2]
            change r.val.val.schedule.ref = _
            rw [r.val.property.2]
          refine ⟨a,rfl,?_⟩
          simp only [legEffect,range,Except.ok.injEq]
          exact inserted _ _ _ _ _ _ _ _ _ _ frame ins) h
    dsimp only at all
    change recorded d.case.schedule.ref t q z.val ↔ _
    rw [all]
    change (recorded d.case.schedule.ref t q r.val.val ∨ _) ↔ _
    rw [old,or_assoc]
    rfl

end Obligations.Audit.LedgerPacts
