import Audit.BookTraceLoanLinkedMaturity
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

namespace Timing
inductive Reading where
  | afterLast | fromLast
  deriving DecidableEq

variable (r : Reading) (c : Contract) (a : Entry)

def qualifies (last filed : Nat) :=
  match r with
  | .afterLast => decide (last < filed)
  | .fromLast => decide (last ≤ filed)

def dated := c.schedule.any fun b => b.number == a.number && b.maturity.last.isSome

def retain := c.schedule.any fun b =>
  b.number == a.number && b.maturity.last.any (fun last => qualifies r last a.mark.time.day)

def included := c.actions.filter (retain r c)
def excluded := c.actions.filter (fun x => !(retain r c x))
def project := {c with actions := included r c}

theorem retain_exact :
    retain r c a = true ↔ ∃ b ∈ c.schedule, b.number = a.number ∧
      ∃ last, b.maturity.last = some last ∧ qualifies r last a.mark.time.day = true := by
  simp only [retain,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  apply exists_congr
  intro b
  cases b.maturity.last <;> simp [Option.any]

theorem included_exact : a ∈ (project r c).actions ↔ a ∈ c.actions ∧ retain r c a = true := by
  simp only [project,included,List.mem_filter]

theorem partition :
    (a ∈ c.actions ↔ a ∈ (project r c).actions ∨ a ∈ excluded r c) ∧
    ¬(a ∈ (project r c).actions ∧ a ∈ excluded r c) := by
  rw [included_exact]
  cases h : retain r c a <;> simp [excluded,List.mem_filter,h]

theorem monotone (h : a ∈ (project .afterLast c).actions) :
    a ∈ (project .fromLast c).actions := by
  obtain ⟨mem,e⟩ := (included_exact ..).mp h
  obtain ⟨b,hb,num,last,date,ok⟩ := (retain_exact ..).mp e
  refine (included_exact ..).mpr ⟨mem,(retain_exact ..).mpr ⟨b,hb,num,last,date,?_⟩⟩
  simp [qualifies] at ok ⊢
  omega

theorem boundary (h : a ∈ (project .fromLast c).actions)
    (miss : a ∉ (project .afterLast c).actions) :
    ∃ b ∈ c.schedule, b.number = a.number ∧ b.maturity.last = some a.mark.time.day := by
  obtain ⟨mem,e⟩ := (included_exact ..).mp h
  obtain ⟨b,hb,num,last,date,ok⟩ := (retain_exact ..).mp e
  have neg : ¬last < a.mark.time.day := by
    intro lt
    exact miss ((included_exact ..).mpr ⟨mem,(retain_exact ..).mpr
      ⟨b,hb,num,last,date,by simp [qualifies,lt]⟩⟩)
  simp [qualifies] at ok
  exact ⟨b,hb,num,by rw [date,show last = a.mark.time.day by omega]⟩

theorem valid (h : c.validParts = true) : (project r c).validParts = true := by
  apply (parts_exact _).mpr
  exact fun x mem => (parts_exact c).mp h x ((included_exact ..).mp mem).1
end Timing

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
