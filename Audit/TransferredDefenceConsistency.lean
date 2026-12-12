import Obligations.TransferredDefences
import Obligations.Consistency

namespace Obligations.Audit.TransferredDefenceConsistency
open Surety (Moment)
open ClaimTransfer.Defences Consistency

structure History where
  arisen : Moment
  certain : List Moment
  candidates : List Moment

private def included (xs ys : List Moment) := ∀ d ∈ xs, d ∈ ys
private def completion (h : History) (xs : List Moment) :=
  included h.certain xs ∧ included xs h.candidates
private def clearAt (h : History) (xs : List Moment) := ∀ d ∈ xs, d.before h.arisen = false
private def result (h : History) :=
  (NoticeDates.mk (firstNotice h.certain) (firstNotice h.candidates)).admits h.arisen

private theorem anti (h : History) {xs ys} (sub : included xs ys) (ok : clearAt h ys) :
    clearAt h xs := fun d hd => ok d (sub d hd)

private theorem classify (h : History) :
    (result h = .ok false ↔ ¬ clearAt h h.certain) ∧
    (result h = .ok true ↔ clearAt h h.certain ∧ clearAt h h.candidates) ∧
    (result h = .error .delivery ↔ clearAt h h.certain ∧ ¬ clearAt h h.candidates) := by
  unfold result NoticeDates.admits clearAt
  rw [← survivesFirstNotice,← survivesFirstNotice]
  cases survives h.arisen (firstNotice h.certain) <;>
    cases survives h.arisen (firstNotice h.candidates) <;> simp

theorem admissible_iff (h : History) (sub : included h.certain h.candidates) :
    (result h = .ok true ↔ ∀ xs, completion h xs → clearAt h xs) ∧
    (result h = .ok false ↔ ∀ xs, completion h xs → ¬ clearAt h xs) ∧
    (result h = .error .delivery ↔ ∃ xs ys, completion h xs ∧ completion h ys ∧
      clearAt h xs ∧ ¬ clearAt h ys) := by
  obtain ⟨neg,pos,err⟩ := classify h
  have least : completion h h.certain := ⟨fun _ m => m,sub⟩
  have most : completion h h.candidates := ⟨sub,fun _ m => m⟩
  refine ⟨pos.trans ⟨fun ok xs cx => anti h cx.2 ok.2,fun all => ⟨all _ least,all _ most⟩⟩,
    neg.trans ⟨fun no xs cx clear => no (anti h cx.1 clear),fun all => all _ least⟩,err.trans ?_⟩
  constructor
  · intro ⟨ok,no⟩; exact ⟨_,_,least,most,ok,no⟩
  · intro ⟨xs,ys,cx,cy,ok,no⟩
    exact ⟨anti h cx.1 ok,fun all => no (anti h cy.2 all)⟩

/-- Любой успешный результат извлечения уведомлений из дела имеет
интерпретацию через все допустимые варианты доставки. -/
theorem case_interpretation [DecidableEq K] [DecidableEq P] [DecidableEq I]
    (chain : ClaimTransfer.Series K P I) (cut arisen : Moment) (r : Record K P) (dates : NoticeDates)
    (ok : originalNoticeDates chain cut r = .ok dates) :
    ∃ h : History, h.arisen = arisen ∧
      (dates.admits arisen = .ok true ↔ ∀ xs, completion h xs → clearAt h xs) ∧
      (dates.admits arisen = .ok false ↔ ∀ xs, completion h xs → ¬ clearAt h xs) ∧
      (dates.admits arisen = .error .delivery ↔ ∃ xs ys, completion h xs ∧ completion h ys ∧
        clearAt h xs ∧ ¬ clearAt h ys) := by
  obtain ⟨certain,candidates,sub,hc,ha⟩ := originalDatesWitness _ _ _ _ ok
  let h : History := ⟨arisen,certain,candidates⟩
  have eq : dates = ⟨firstNotice certain,firstNotice candidates⟩ := by cases dates; simp_all
  exact ⟨h,rfl,eq.symm ▸ admissible_iff h sub⟩

inductive Finding where
  | answer (r : Except Problem Bool)
  | preserved | later | disputed

def model : Model History Unit Unit Unit Finding (Except Problem Bool) where
  admissible a := included a.history.certain a.history.candidates
  possible a o := let h := a.history
    (o = .ok true ↔ ∀ xs, completion h xs → clearAt h xs) ∧
    (o = .ok false ↔ ∀ xs, completion h xs → ¬ clearAt h xs) ∧
    (o = .error .delivery ↔ ∃ xs ys, completion h xs ∧ completion h ys ∧ clearAt h xs ∧ ¬ clearAt h ys)
  derives a _ _ f := let h := a.history
    match f with
    | .answer r => r = result h
    | .preserved => clearAt h h.candidates
    | .later => ¬ clearAt h h.certain
    | .disputed => clearAt h h.certain ∧ ¬ clearAt h h.candidates
  satisfies o _ f := match f with
    | .answer r => r = o
    | .preserved => o = .ok true
    | .later => o = .ok false
    | .disputed => o = .error .delivery
  gap _ _ := False

theorem defence_realizable : JointlyRealizable model := by
  intro a sub
  refine ⟨result a.history,admissible_iff _ sub,?_⟩
  intro _ _ f rule
  obtain ⟨neg,pos,err⟩ := classify a.history
  cases f with
  | answer _ => exact rule
  | preserved => exact pos.mpr ⟨anti _ sub rule,rule⟩
  | later => exact neg.mpr rule
  | disputed => exact err.mpr rule

theorem defence_compatible : Compatible model := joint_implies_compatible _ defence_realizable

/-- Внутри одного дня подтверждённая доставка была в третий момент,
спорная могла произойти в первый. Проверены обе границы и промежуток. -/
example :
    let one : Moment := ⟨7,1⟩
    let two : Moment := ⟨7,2⟩
    let three : Moment := ⟨7,3⟩
    let four : Moment := ⟨7,4⟩
    let check := fun t => result ⟨t,[three],[three,one]⟩
    check one = .ok true ∧ check two = .error .delivery ∧
    check three = .error .delivery ∧ check four = .ok false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Obligations.Audit.TransferredDefenceConsistency
