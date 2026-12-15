import Audit.BookTraceLoanAtlasScreen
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

variable (i : I) (x : Input)
local notation "U" => requests fs source xs
local notation "ok" => screen fs held test ids source xs p js

def window : Option (Nat × Nat) :=
  if ok then (read (fs i) x).map (bounds U p js) else none

theorem window_exact (files : ∀ a, a ∈ ids) (cover : ∀ j, j ∈ js) (n : Nat) :
    (∃ z, window fs held test ids source xs p js i x = some z ∧ z.1 ≤ n ∧ n ≤ z.2) ↔
      ∃ g q, joint fs held test source xs p g ∧ read (fs i) x = some q ∧
        g (issue q) = decisionOf n := by
  constructor
  · rintro ⟨z,e,a,b⟩
    unfold window at e
    split at e
    · rename_i passed
      rw [screen,Bool.and_eq_true] at passed
      obtain ⟨valid,yes⟩ := passed
      have admitted j := read_valid _ _ _ (decoded _ _ _ _ cover valid j)
      cases h : read (fs i) x with
      | none => simp [h] at e
      | some q =>
        simp only [h,Option.map,Option.some.injEq] at e
        subst z
        obtain ⟨k,rule,g,modelG,hit⟩ := (exact_value _ _ _ _ _ _ _ files cover admitted q
          (read_valid _ _ _ h) n).mpr ⟨yes,a,b⟩
        exact ⟨g,q,(joint_exact _ _ _ _ _ _ _ cover g).mpr ⟨valid,k,rule,modelG⟩,rfl,hit⟩
    contradiction
  rintro ⟨g,q,h,readQ,hit⟩
  have passed := (screen_exact _ _ _ _ _ _ _ _ files cover).mpr ⟨g,h⟩
  obtain ⟨valid,k,rule,good⟩ := (joint_exact _ _ _ _ _ _ _ cover _).mp h
  have admitted j := read_valid _ _ _ (decoded _ _ _ _ cover valid j)
  have range := (exact_value _ _ _ _ _ _ _ files cover admitted q
      (read_valid _ _ _ readQ) n).mp ⟨k,rule,g,good,hit⟩
  exact ⟨_,by simp [window,passed,readQ],range.2⟩
end Atlas
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
