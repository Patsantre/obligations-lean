import Audit.BookFillFinalView
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookExit hiding t
variable {P : Type} [DecidableEq P]
variable (f : Finale P) (t : BookReadings.Terms) (r : Profile)
local notation "A" => f.account
local notation "N" => f.notice
local notation "B" => f.book
local notation "D" => f.date
local notation "V" => f.provider
local notation "E" => f.vote

structure FinalOK : Prop where
  priority : (race A f.rival).supported (BookExit.t A 8) (BookExit.t A 9)
  expires : f.notice.active.limitationExpired.atTime D = some true
  held : holding A V f.rival 3 V
  outside : V ≠ f.account.key.debtor
  accord : BookExit.check A (BookExit.reading r) f.part
  released : releaseCheck A f.objected f.intact
  changedDebt : ∃ z, changed A V E z
  consent : ∃ b, (deed A V E).continues (instrument A V) (BookExit.t A 6) = .ok b
  first : MaintenanceConsistency.due (support A).history (BookExit.t A 1).day .first = .ok f.account.rest
  second : MaintenanceConsistency.due (support A).history (BookExit.t A 1).day .second = .ok 3
  diff : f.account.due - f.account.rest = 3
  contract : (risk A).contractAmount (BookExit.t A 4) (BookExit.t A 6) = .ok f.account.due
  award : (risk A).awarded (BookExit.t A 4) (BookExit.t A 6) = .ok f.account.due
  balance : (risk A).balance (BookExit.t A 4) (BookExit.t A 6) = .ok f.account.rest

theorem barred_run (ok : FinalOK f r) :
    ∃ z, Setoff.evaluate B [N] D = .ok z ∧ z.entries = [] := by
  have empty := Setoff.barredNotice B N D (Setoff.activeLimitationBars N D ok.expires)
  cases eq : Setoff.evaluate B [N] D with
  | error err => rw [eq] at empty; contradiction
  | ok z =>
    rw [eq] at empty
    exact ⟨z,rfl,Except.ok.inj empty⟩

theorem final_valid (ok : FinalOK f r) : finalValid f t r := by
  intro i
  cases i
  · change (BookExit.t A 6).before (BookExit.t A 1) = false
    simp [Moment.before,BookExit.t]; omega
  · exact ok.priority
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · obtain ⟨z,run,_⟩ := barred_run f r ok
    exact ⟨z,run⟩
  · exact ok.expires
  · trivial
  · obtain ⟨z,run,_⟩ := ok.held
    exact ⟨z,run⟩
  · trivial
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

variable (x : FinalAnswers P)

theorem final_equal (ok : FinalOK f r) (sol : finalSolved f t r x)
    (i : FinalKey) (free : LocalVariants.restricted (finalRoot i) = false)
    {v : (finalCell P i).Outcome}
    (h : Witness (finalCell P i).model (finalRequest f t r i) v) : x i = v := by
  have fixed := afterBank_fixed _ ((bankRemaining_exact _).mp
    (show bankRemaining (finalRoot i) = true by cases i <;> rfl))
  have same := LocalVariants.fixed_same _ fixed _ _ _ _ (final_valid f t r ok i) (sol i) h
  simpa [LocalVariants.same,free] using same

end Obligations.Audit.BookFill
