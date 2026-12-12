import Obligations.SuccessiveNotice
import Obligations.Consistency

namespace Obligations.Audit.AssignmentNoticeConsistency
open ClaimTransfer Consistency

private def gaps (rs : List (LinkReport K P)) : List K :=
  (rs.filter fun r => r.passed && !r.established).map LinkReport.deal

theorem unproved_history (rs : List (LinkReport K P)) (start : Review K P) :
    (rs.foldl Review.read start).unproved = start.unproved ++ gaps rs := by
  induction rs generalizing start with
  | nil => simp [gaps]
  | cons r rs ih =>
    rw [List.foldl_cons,ih]
    cases p : r.passed <;> cases e : r.established <;>
      simp [Review.read,gaps,p,e,List.filter,List.append_assoc]

theorem silent_suffix (rs : List (LinkReport K P)) (start : Review K P)
    (silent : ∀ r ∈ rs, r.notified = false) : (rs.foldl Review.read start).advice = start.advice := by
  induction rs generalizing start with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons,ih _ (fun x hx => silent x (by simp [hx]))]
    simp [Review.read,silent r (by simp)]

structure History (K P : Type) where
  original : P
  earlier : List (LinkReport K P)
  last : LinkReport K P
  suffix : List (LinkReport K P)

private def opening (h : History K P) : Review K P := {advice := {notifiedPayee := h.original}}
private def priorPayee (start : P) (rs : List (LinkReport K P)) :=
  rs.foldl (fun who r => if r.notified then r.named else who) start

private theorem payee_history (rs : List (LinkReport K P)) (s : Review K P) :
    (rs.foldl Review.read s).advice.notifiedPayee = priorPayee s.advice.notifiedPayee rs := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons,ih]
    cases n : r.notified <;> simp [Review.read,priorPayee,n]

private def expected (h : History K P) : Advice K P :=
  let missing := gaps (h.earlier ++ [h.last])
  ⟨h.last.named,some h.last.deal,missing,if !missing.isEmpty && h.last.reasonableTimeElapsed then
    some (priorPayee h.original h.earlier) else none⟩

private def ready (h : History K P) := h.last.notified = true ∧ ∀ r ∈ h.suffix, r.notified = false

theorem last_advice (h : History K P) (valid : ready h) :
    ((h.earlier ++ [h.last] ++ h.suffix).foldl Review.read (opening h)).advice = expected h := by
  obtain ⟨last,silent⟩ := valid
  rw [List.foldl_append,silent_suffix _ _ silent,List.foldl_append]
  have miss := unproved_history (h.earlier ++ [h.last]) (opening h)
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at miss
  simp only [List.foldl_cons,List.foldl_nil]
  unfold expected
  have transition := payee_history h.earlier (opening h)
  simp only [Review.read,last,if_true] at miss ⊢
  simp only [opening,List.nil_append] at miss
  change _ = priorPayee h.original h.earlier at transition
  rw [← miss,← transition]
  rfl

inductive Finding (K P : Type) where
  | instruction (v : Advice K P)
  | payee (who : P)
  | proof (xs : List K)
  | alternative (who : Option P)

def model : Model (History K P) Unit Unit Unit (Finding K P) (Advice K P) where
  admissible a := ready a.history
  possible a o := o = expected a.history
  derives a _ _ result := let h := a.history
    match result with
    | .instruction v => v = ((h.earlier ++ [h.last] ++ h.suffix).foldl Review.read (opening h)).advice
    | .payee p => p = h.last.named
    | .proof xs => xs = gaps (h.earlier ++ [h.last])
    | .alternative p => p = (expected h).mayAlsoPay
  satisfies o _ result := match result with
    | .instruction v => v = o
    | .payee p => p = o.notifiedPayee
    | .proof xs => xs = o.missing
    | .alternative p => p = o.mayAlsoPay
  gap _ _ := False

theorem notice_realizable : JointlyRealizable (model (K := K) (P := P)) := by
  intro a valid
  refine ⟨expected a.history,rfl,?_⟩
  intro _ _ f rule
  cases f with
  | instruction _ => exact rule.trans (last_advice _ valid)
  | payee _ | proof _ | alternative _ => exact rule

theorem notice_compatible : Compatible (model (K := K) (P := P)) := joint_implies_compatible _ notice_realizable

end Obligations.Audit.AssignmentNoticeConsistency
