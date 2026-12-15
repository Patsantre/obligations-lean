import Audit.BookTraceLoanRaw
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

def sameActions (a b : Contract) :=
  a.actions.all (fun x => decide (x ∈ b.actions)) && b.actions.all (fun x => decide (x ∈ a.actions))

theorem actions_exact (a b : Contract) :
    sameActions a b = true ↔ (fun x => x ∈ a.actions) = (fun x => x ∈ b.actions) := by
  simp only [sameActions,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    exact funext fun x => propext ⟨h.1 x,h.2 x⟩
  intro e
  exact ⟨fun x => (congrFun e x).mp,fun x => (congrFun e x).mpr⟩

def sameKey (mode : Mode) (a b : Contract) (r s : Report Party) :=
  match mode with
  | .short => true
  | .dated => sameActions a b
  | .full => decide (r.evidence = s.evidence) && sameActions a b

theorem sameKey_exact (mode : Mode) (a b : Contract) (r s : Report Party) :
    sameKey mode a b r s = true ↔ key mode a r = key mode b s := by
  cases mode <;> simp only [sameKey,key,Prod.mk.injEq,Option.some.injEq,Bool.and_eq_true,
    decide_eq_true_eq,actions_exact,true_and]
  all_goals simp

structure Line (P : Type) where
  report : Report P
  terms : Contract
  question : Request

def compareRows (mode : Mode) : Option (Line Party) → Option (Line Party) → Bool
  | some a,some b =>
    if sameKey mode a.terms b.terms a.report b.report && decide (fieldsOf a.question = fieldsOf b.question)
    then decide (floorAt a.question a.report.result ≤ ceilingAt b.question b.report.result)
    else true
  | _,_ => false

theorem compare_exact (mode : Mode) (a b : Line Party) :
    compareRows mode (some a) (some b) = true ↔
      (key mode a.terms a.report = key mode b.terms b.report → a.question = b.question →
        floorAt a.question a.report.result ≤ ceilingAt b.question b.report.result) := by
  simp only [compareRows]
  split
  · next h =>
      simp only [Bool.and_eq_true,sameKey_exact,decide_eq_true_eq,fields_exact] at h
      rw [decide_eq_true_eq]
      exact ⟨fun l _ _ => l,fun f => f h.1 h.2⟩
  · next h =>
      simp only [Bool.and_eq_true,sameKey_exact,decide_eq_true_eq,fields_exact] at h
      exact ⟨fun _ a b => (h ⟨a,b⟩).elim,fun _ => rfl⟩

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
