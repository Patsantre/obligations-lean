import Audit.BatchDelta

namespace Obligations.Audit.BatchRows
open BatchDelta Setoff Discharge
open Surety (Moment)
open Subsidiary (Portion)
variable {P : Type} [DecidableEq P]
variable (k : Target String P) (u : Nat)

def counts (r : Record String P) :=
  r.target == k && match r.extent with
    | .part p => p.has u
    | _ => false

def uses (rs : List (Record String P)) := (rs.filter (counts k u)).length

def evidence (cut seen : Moment) (rs : List (Record String P)) :=
  ∃ id p r, r ∈ rs ∧ JournalRecords.posted k cut seen id p r = true ∧ p.has u = true

variable {seen : Moment} {s : Stage P}
variable {rs rows : List (Record String P)} {ms out : List Match}

theorem keep (h : Trace seen s rs ms rows out) (r : Record String P) (m : r ∈ rs) :
    r ∈ rows := by
  induction h with
  | start => exact m
  | add _ _ _ _ _ _ _ ih => exact .tail _ (.tail _ ih)

theorem support (cut : Moment) (date : cut.before s.effective = false)
    (h : Trace seen s rs ms rows out) (more : uses k u rs < uses k u rows) :
    evidence k u cut seen rows := by
  induction h with
  | start => omega
  | @add prior _xs _ x id _ time _ _ ih =>
    have self : seen.before seen = false := by simp [Moment.before]
    by_cases active : s.notice.active.target = k ∧ x.activePart.has u = true
    · exact ⟨s.notice.id,x.activePart,_,.head _,
        by simp [JournalRecords.posted,active.1,time,date,ClaimTransfer.Statutory.Evidence.atTime,self],active.2⟩
    by_cases passive : s.notice.passive.target = k ∧ x.passivePart.has u = true
    · exact ⟨s.notice.id,x.passivePart,_,.tail _ (.head _),
        by simp [JournalRecords.posted,passive.1,time,date,ClaimTransfer.Statutory.Evidence.atTime,self],passive.2⟩
    have old : uses k u rs < uses k u prior := by
      have a : (s.notice.active.target == k && x.activePart.has u) = false := by
        cases e : (s.notice.active.target == k && x.activePart.has u)
        · rfl
        exact False.elim (active (by simpa using e))
      have b : (s.notice.passive.target == k && x.passivePart.has u) = false := by
        cases e : (s.notice.passive.target == k && x.passivePart.has u)
        · rfl
        exact False.elim (passive (by simpa using e))
      simpa [uses,List.filter,counts,a,b] using more
    obtain ⟨i,p,r,m,t,b⟩ := ih old
    exact ⟨i,p,r,.tail _ (.tail _ m),t,b⟩

theorem total (h : Trace seen s rs ms rows out) :
    uses k u rows + (if s.notice.active.target = k then Match.unitCount ms true u else 0) +
      (if s.notice.passive.target = k then Match.unitCount ms false u else 0) =
    uses k u rs + (if s.notice.active.target = k then Match.unitCount out true u else 0) +
      (if s.notice.passive.target = k then Match.unitCount out false u else 0) := by
  induction h with
  | start => rfl
  | add _ m _ _ _ _ _ ih =>
    have cmp (t : Target String P) : (t == k) = decide (t = k) := by
      by_cases h : t = k
      · simp [h]
      simp [h,(beq_eq_false_iff_ne _ _).mpr h]
    by_cases a : s.notice.active.target = k <;> by_cases b : s.notice.passive.target = k <;>
      cases x : m.activePart.has u <;> cases y : m.passivePart.has u <;>
      simp [uses,List.filter,counts,a,b,x,y,Match.unitCount,cmp] at ih ⊢ <;> omega

end Obligations.Audit.BatchRows
