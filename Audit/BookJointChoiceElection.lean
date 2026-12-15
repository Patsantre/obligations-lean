import Audit.BookJointChoiceCompact
namespace Obligations.Audit.BookJointChoice
open BookText ParagraphFields
variable {E J : Type}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open ChoiceOfPerformance ChoiceSettlement ChoiceTiming PerformanceTerm
variable {P : Type}

structure Docket (P E : Type) where
  duty : AlternativeDuty P E
  options : List (Content E)
  full : ∀ c, c ∈ options ↔ duty.terms.available c
  decide : DecidablePred duty.terms.available
  limit : Deadline duty.terms.holder
  calendar : Calendar
  formed : Nat
  cut : Nat
  history : List (ChoiceTiming.Event (Content E))

def Docket.chosen (d : Docket P E) :=
  @determinedAsOf P E d.duty d.decide d.limit d.calendar d.formed d.cut d.history

def Docket.row (d : Docket P E) :=
  match d.chosen with
  | none => d.options
  | some x => [x.duty.content]

def Docket.fulfilled (d : Docket P E) (seen : E → Prop) :=
  match d.chosen with
  | none => ∃ c, d.duty.terms.available c ∧ Content.Respected seen c
  | some x => x.duty.debtor = d.duty.debtor ∧ x.duty.creditor = d.duty.creditor ∧
      d.duty.terms.available x.duty.content ∧ Content.Respected seen x.duty.content

theorem authorized (d : Docket P E) (x : Determined P E) (found : d.chosen = some x) :
    x.duty.debtor = d.duty.debtor ∧ x.duty.creditor = d.duty.creditor ∧
    d.duty.terms.available x.duty.content := by
  letI := d.decide
  unfold Docket.chosen determinedAsOf at found
  cases h : electionAsOf d.duty.terms d.limit d.calendar d.formed d.cut d.history with
  | none => simp [h] at found
  | some el =>
    simp [h] at found
    subst x
    refine ⟨rfl,rfl,?_⟩
    change d.duty.terms.available el.selected
    have allowed : ∀ stage init c, Fixes d.duty.terms stage init (.fixed c) →
        d.duty.terms.available c := by
      intro stage init c proof
      cases proof <;> assumption
    exact allowed _ _ _ el.authorized

theorem meaning (d : Docket P E) (seen : E → Prop) :
    covers seen d.row ↔ d.fulfilled seen := by
  unfold Docket.row Docket.fulfilled
  cases h : d.chosen with
  | none => simp [covers,d.full]
  | some x =>
    obtain ⟨a,b,c⟩ := authorized d x h
    simp [covers,a,b,c]

theorem fixed (d : Docket P E) (x : Determined P E) (hit : d.chosen = some x) :
    d.row = [x.duty.content] ∧ x.duty.content ∈ d.options := by
  exact ⟨by simp [Docket.row,hit],(d.full _).mpr (authorized _ _ hit).2.2⟩

end Obligations.Audit.BookJointChoice
