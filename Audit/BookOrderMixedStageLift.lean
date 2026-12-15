import Audit.BookOrderMixedStageRank
import Audit.BookOrderMixedConservative
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

def timeOrder : List Moment → Prop
  | [] => True
  | m :: ms => (∀ n ∈ ms, n.before m = false) ∧ timeOrder ms

theorem orderedDates (xs : Stages P) (h : Setoff.Chronological xs) :
    timeOrder (xs.map Stage.decision) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_,ih h.2⟩
    intro n m
    obtain ⟨y,hit,rfl⟩ := List.mem_map.mp m
    have le := h.1 y hit
    simp [Stage.earlier] at le
    exact le.1

theorem ranked (g : Relation) (lin : Linear g) (xs : Stages P)
    (ok : strictly g xs) (dates : timeOrder (xs.map Stage.decision)) :
    aligned (clocked g) xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [aligned,Bool.and_eq_true,List.all_eq_true]
    refine ⟨?_,ih ok.2 dates.2⟩
    intro y m
    have late : (event y).1.before (event x).1 = false :=
      dates.1 _ (List.mem_map_of_mem Stage.decision m)
    simp [clocked,late,reverse lin _ _ (ok.1 y m)]

def merge (r : Relation) (xs : Stages P) := clocked (full (extend r) xs)
theorem projection (r : Relation) (h : chronological r) (xs : Stages P) :
    chronological (merge r xs) ∧ restrict (merge r xs) = r := by
  obtain ⟨ok,eq⟩ := extend_exact h
  have lin := priority_linear (targets xs) _ (linearRank (extend r) ok.1 xs)
  refine ⟨ordered lin,?_⟩
  have no (e : Event) : incoming (targets xs) (original e) = false :=
    miss (fun _ _ => Ne.symm (separateKinds _ _ _ _))
  funext e
  by_cases same : e.1.1 = e.2.1
  · have old : extend r (original e.1,original e.2) = r e := congrFun eq e
    have t : (original e.1).1 = (original e.2).1 := same
    simp only [restrict,Function.comp_apply,liftEdge,merge,clocked,full,prioritize,no,if_true,
      rank_old,old,t]
    simp [Moment.before]
  exact (fixed (ordered lin) (liftEdge e) (.inl same)).trans (fixed h e (.inl same)).symm

theorem realizeOrder (b : Discharge.Book String P) (ns : List (Setoff.Notice P)) (seen : Moment)
    {xs ys : Stages P} (read : noticeStages b ns seen = .ok xs) (ord : StageOrder (byDecision xs) ys)
    (r : Relation) (h : chronological r) : trace b ns seen (merge r ys) ys := by
  have dates := orderedDates _ (byDecision_ordered xs)
  rw [(order_preserves_stages ord).1] at dates
  have lin := priority_linear (targets ys) _ (linearRank (extend r) (extend_exact h).1.1 ys)
  refine ⟨xs,read,ord,?_⟩
  rw [precedes,Bool.and_eq_true,List.all_eq_true]
  refine ⟨ranked _ lin ys (pushed (rank_ok _ ys (freshOrder seen b ns read ord))) dates,?_⟩
  intro s m
  have no : incoming (targets ys) (issued s) = false := by
    apply miss
    intro x _
    simp [event,decision,issued,delivery,extra_inj]
  have yes := (has ys (event s)).mpr ⟨s,m,rfl⟩
  have pushedFirst : full (extend r) ys (issued s,event s) = true := by
    simp [full,prioritize,no,yes]
  obtain ⟨_,_,_,t,del,date⟩ := sourced b ns seen read ord s m
  simp only [merge,clocked,pushedFirst,Bool.and_true,Bool.or_eq_true,decide_eq_true_eq]
  change ((issued s).1.before s.decision = true ∨ (issued s).1 = s.decision)
  have st : (issued s).1 = t := by simp [issued,delivery,extra,del]
  rw [st,date]
  split
  · exact .inr rfl
  rename_i off
  by_cases eq : t = s.effective
  · exact .inr eq
  exact .inl (earlier _ _ (Ne.symm eq) off)

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
