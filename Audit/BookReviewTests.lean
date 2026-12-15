import Audit.BookReviewPolicy
import Audit.BookReviewJoint
import Audit.BookReviewFile
import Audit.BookCashElectionTests

namespace Obligations.Audit.BookReview
open ChoiceTiming ChoiceOfPerformance PerformanceTerm ChoiceCalendarOrder Consistency
variable {P : Type} [DecidableEq P]

private def options : ChoiceOfPerformance.Alternative Bool :=
  {available := fun _ => True,multiple := ⟨false,true,by decide,trivial,trivial⟩}
private instance : DecidablePred options.available := fun _ => isTrue trivial

private def file (trigger : Trigger) (events : List (Event Bool)) (cut known : Nat) :
    Assessment (History options) Unit :=
  ⟨⟨Deadline.byPerformanceTerm,trigger,.calendarDays 3 (by decide),{},1,events⟩,⟨cut,0⟩,⟨known,0⟩,()⟩
private def notices : List (Event Bool) :=
  [⟨.notice .creditor (.received 14),true⟩,⟨.notice .debtor (.received 15),false⟩]
private def court := file ⟨none,some ⟨20,some 10⟩⟩ notices
private def tie : List (Event Bool) :=
  [⟨.notice .debtor (.received 12),true⟩,⟨.notice .debtor (.received 12),false⟩]
private def sameDay := file ⟨some 10,none⟩ tie 20 20

theorem delayed :
    openQuestion options (court 19 19) = false ∧ openQuestion options (court 19 20) = true ∧
    justified options (court 19 20) .declaration (some (15,false)) ∧
    justified options (court 19 20) .retrospective (some (14,true)) ∧
    justified options (court 13 20) .retrospective none := by
  refine ⟨rfl,rfl,(justified_iff ..).mpr ?_,(justified_iff ..).mpr ?_,(justified_iff ..).mpr ?_⟩
  all_goals decide

theorem tie_hidden :
    reviewChoiceAfterEvent options Deadline.byPerformanceTerm ⟨some 10,none⟩
      (.calendarDays 3 (by decide)) {} 1 20 tie = .agreed (some (12,true)) ∧
    openQuestion options sameDay = true ∧
    justified options sameDay .declaration (some (12,false)) ∧
    justified options sameDay .declaration (some (12,true)) := by
  exact ⟨rfl,rfl,(justified_iff ..).mpr (by decide),(justified_iff ..).mpr (by decide)⟩

theorem strict_counterexample :
    ¬ JointlyRealizable (strict options (fun t => t.knownThrough.before t.cut = false)) := by
  intro works
  have wrong := (strict_iff ..).mp works sameDay rfl
  exact Bool.noConfusion (tie_hidden.2.1.symm.trans wrong)

example : openQuestion options (file ⟨some 10,none⟩ (notices ++ notices) 20 20) = false := rfl
example : openQuestion options (file ⟨some 10,none⟩ tie.reverse 20 20) = true := rfl
example : openQuestion options (file ⟨none,some ⟨20,none⟩⟩ notices 19 20) = false := rfl

theorem repair_selected :
    let f := BookCashElectionTests.file
    let late : Event (Content BookElection.Act) :=
      ⟨.notice .creditor (.received 8),(BookElection.pair f).main⟩
    let rows := [late,request f,request f]
    letI : DecidablePred (BookElection.options f).available :=
      fun p => inferInstanceAs (Decidable (p = (BookElection.pair f).main ∨ p = (BookElection.pair f).substitute))
    BookElection.alternativeLaw f (BookElection.pair f).substitute ∧
    ∀ x, x ∈ picks (BookElection.options f) (BookElection.limit f) {} f.formed 14 rows ↔
      x = some (7,.perform (.work "ремонт")) := by
  intro f late rows
  apply file_joint f 14 (show 7 ≤ 14 by decide) rows (by simp [rows])
  intro v mem diff e h
  simp [rows] at mem
  rcases mem with rfl|rfl
  · have eq : e = ⟨(BookElection.pair f).main,8,.deadlineMissed,.creditorDemands,
        .afterDeadline (Or.inl rfl)⟩ := Option.some.inj (h.symm.trans rfl)
    rw [eq]
    exact show 7 < 8 by decide
  · contradiction

private def double (who : Holder) :=
  file ⟨none,some ⟨20,some 10⟩⟩
    [⟨.notice who (.received 15),true⟩,⟨.notice who (.received 15),false⟩] 19 20

private def twoCases (t : Assessment (History options) Unit) :=
  t = double .debtor ∨ t = double .creditor

theorem pointwise_only :
    (∀ t, twoCases t → ∃ r, ambiguous options t false r = false) ∧
    (¬ ∃ r, JointlyRealizable (withReading options twoCases (fun _ => false) r)) ∧
    (∀ r, JointlyRealizable (withReading options twoCases (fun _ => true) r)) := by
  refine ⟨?_,(counterexamples ..).mpr ⟨double .debtor,double .creditor,.inl rfl,.inr rfl,rfl,rfl⟩,
    with_order options twoCases⟩
  rintro t (rfl|rfl)
  · exact ⟨.retrospective,rfl⟩
  · exact ⟨.declaration,rfl⟩

theorem court_ordered :
    (∀ r, ambiguous options (court 19 20) true r = false) ∧
    orderedValue options (court 19 20) .declaration = some (15,false) ∧
    orderedValue options (court 19 20) .retrospective = some (14,true) :=
  ⟨fun _ => rfl,rfl,rfl⟩

end Obligations.Audit.BookReview
