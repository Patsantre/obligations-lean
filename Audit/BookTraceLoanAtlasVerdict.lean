import Audit.BookTraceLoanAtlasReading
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

namespace Atlas
open Versions.Catalog Identity

variable {I J : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (test : (I → Cash → Nat) → Bool) (ids : List I)
  (source : J → I) (xs : J → Input) (p : J → Protected) (js : List J)

variable (r : Reading) (i : I) (x : Input)
local notation "U" => requests fs source xs
local notation "V" => project r ∘ U

inductive Verdict where
  | archive
  | evidence
  | conflict
  | target
  | interval (low high : Nat)
  deriving DecidableEq, Repr

def decideRange : Verdict :=
  if testCash fs held ids test then
    if checked fs source xs js then
      if check V p js then
        match read (fs i) x with
        | none => .target
        | some q =>
          let z := bounds V p js (project r q)
          .interval z.1 z.2
      else .conflict
    else .evidence
  else .archive

def Verdict.permits (n : Nat) : Verdict → Prop
  | .interval a b => a ≤ n ∧ n ≤ b
  | _ => False

theorem computed (n : Nat) :
    Verdict.permits n (decideRange fs held test ids source xs p js r i x) ↔
      checked fs source xs js = true ∧ ∃ q, read (fs i) x = some q ∧
        passes V p js fs held test ids = true ∧
        (bounds V p js (project r q)).1 ≤ n ∧ n ≤ (bounds V p js (project r q)).2 := by
  cases a : testCash fs held ids test <;> cases b : checked fs source xs js <;>
    cases c : check V p js <;> cases d : read (fs i) x <;>
    simp [decideRange,Verdict.permits,passes,a,b,c,d]

theorem verdict_exact (files : ∀ a, a ∈ ids) (cover : ∀ j, j ∈ js) (n : Nat) :
    Verdict.permits n (decideRange fs held test ids source xs p js r i x) ↔
      ∃ g q, joint fs held test source xs p g ∧ respects r g ∧ read (fs i) x = some q ∧
        g (issue q) = decisionOf n := by
  rw [computed]
  constructor
  · rintro ⟨valid,q,h,ok⟩
    have admitted j := read_valid _ _ _ (decoded _ _ _ _ cover valid j)
    obtain ⟨k,rule,g,good,same,hit⟩ :=
      (value_under _ _ _ _ _ _ _ _ files cover admitted q (read_valid _ _ _ h) n).mpr ok
    exact ⟨g,q,(joint_exact _ _ _ _ _ _ _ cover g).mpr ⟨valid,k,rule,good⟩,same,h,hit⟩
  rintro ⟨g,q,h,same,readQ,hit⟩
  obtain ⟨valid,k,rule,good⟩ := (joint_exact _ _ _ _ _ _ _ cover _).mp h
  have admitted j := read_valid _ _ _ (decoded _ _ _ _ cover valid j)
  exact ⟨valid,q,readQ,(value_under _ _ _ _ _ _ _ _ files cover admitted q
    (read_valid _ _ _ readQ) n).mp ⟨k,rule,g,good,same,hit⟩⟩
end Atlas
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
