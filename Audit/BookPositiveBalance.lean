import Audit.BookPositiveRows
namespace Obligations.Audit.BookPositive
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake

variable (f : Finale P) (e : Evidence P T) (t : Terms) (x : FinalAnswers P)

def balanced :=
  (x .posting).applied f.notice.id = (x .assigned).1 ∧
  (x .posting).entries = x .bar ∧
  (x .assigned).1 = f.assignment.applied ∧
  (x .assigned).2 = f.assignment.holderRemaining ∧
  f.assignment.retained + (x .assigned).2 + (x .assigned).1 =
    f.assignment.retained + f.assignment.holderBefore ∧
  SetoffPostingConsistency.volume f.notice.id (x .posting).book.records =
    2 * (x .assigned).1

theorem balance (h : solves f e t x) : balanced f x := by
  have w := h.2.1 .assigned (by simp [ordinary])
  have amount : (x .assigned).1 = f.assignment.applied := w.1.1
  have left : (x .assigned).2 = f.assignment.holderRemaining :=
    (w.2 () () (.leftWithHolder _) rfl).symm
  have id := (BookSetoffIntake.identity _ _ ((execution_exact ..).mp h.1)).1
  have ar : f.assignment.ledger.applied f.notice.id = f.assignment.applied := by
    unfold Result.applied; rw [id]
  obtain ⟨cut,date,_,shared,_⟩ := h.1
  have run := (AssignedExecution.exact (checkedAt f e cut) _ ⟨date,rfl⟩).mp shared
  unfold balanced
  rw [h.2.2.1,h.2.2.2.1,amount,left,← ar]
  exact ⟨rfl,rfl,rfl,rfl,by rw [ar]; exact sharesAfterSetoff _,
    AssignedBar.volume _ _ run⟩

theorem positive (h : solves f e t x) (pos : 0 < (x .assigned).1) :
    ∃ cut, f.notice.delivered = some cut ∧
      f.notice.active.limitationExpired.atTime cut = some false ∧
      f.notice.active.limitationExpired.atTime f.date = some false ∧
      ∃ d, AssignedExecution.restored (checkedAt f e cut) d ∧
        AssignedExecution.frame (checkedAt f e cut) f.assignment d ∧
        AssignedExecution.posted (checkedAt f e cut) f.assignment d := by
  rw [(balance _ _ _ _ h).2.2.1] at pos
  obtain ⟨cut,hit,le,shared,w⟩ := h.1
  have date : BookSetoffProof.reviewDate (inputAt f e cut) := ⟨hit,le⟩
  have run := (BookSetoffProof.reviewed _ _ date).mp w
  have nonempty : f.assignment.ledger.entries ≠ [] := by
    intro nil
    simp [Result.applied,Setoff.Result.applied,nil] at pos
  have known := (BookSetoffProof.visible _ _ date run nonempty).1
  obtain ⟨u,deliver,early,_⟩ := BookSetoffProof.documented e.price f.book e.basis f.notice
    .sarbash2016 e.awareness e.early f.assignment run nonempty
  have eq := Option.some.inj (deliver.symm.trans hit)
  subst u
  exact ⟨cut,hit,early,known,AssignedExecution.positive _ _ shared pos⟩

theorem earlier (ok : FinalOK f sarbash) (sup : supported f e)
    (old : finalSolved f t sarbash x) (y : FinalAnswers P) (now : solves f e t y) :
    finalReport f x = finalReport f y := by
  have link := (linked_all _ _ t ok sup).2 x old
  obtain ⟨_,nil,_,none,empty,_⟩ := link
  funext i
  by_cases a : i = .posting
  · subst i
    change (x .posting).applied f.notice.id = (y .posting).applied f.notice.id
    rw [none,now.2.2.1]
    simp [Setoff.Result.applied,nil]
  by_cases b : i = .bar
  · subst i
    change x .bar = y .bar
    rw [empty,now.2.2.2.1,nil]
  exact BookFill.final_same f t sarbash (final_valid f t sarbash ok) i (old i) (now.2.1 i ⟨a,b⟩)
end Obligations.Audit.BookPositive
