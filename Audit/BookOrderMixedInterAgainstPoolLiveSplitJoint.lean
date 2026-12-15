import Audit.BookOrderMixedInterAgainstPoolLiveSplitBridge
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Against
namespace Pool
namespace Live
open Subsidiary (Portion)
namespace Split
variable (t : Moment) (k : Target P) (xs : List (Entry P))
def certified (z : Live.Report P) (y : Record P) :=
  ∃ l, z.lines.find? (fun l => passive l.plan == k) = some l ∧
    follows t z l.plan.a xs y ∧
    sound l.plan.a.history.price.chain.base.claim.quantity y.sheet ∧
    ∀ e ∈ y.log, explained l.plan.a.history.price e

theorem certificate (z : Live.Report P) (y : Record P) :
    branch t k xs z = some y ↔ certified t k xs z y := by
  cases h : z.lines.find? (fun l => passive l.plan == k) with
  | none => simp [branch,h,certified]
  | some l =>
    simp [branch,h,certified,resume_exact]
    intro a
    exact ⟨(safety _ _ _ _ _ a).1,(safety _ _ _ _ _ a).2.1⟩

theorem agreement (z w : Live.Report P) :
    (∀ p, agrees (fun q => view t k xs q p) z w) ↔
      ∃ y u, certified t k xs z y ∧ certified t k xs w u ∧
        ∀ p, amount p y.sheet = amount p u.sheet := by
  simp only [← certificate,agrees,view]
  cases branch t k xs z <;> cases branch t k xs w <;> simp [eq_comm]
  all_goals exact ⟨k.creditor,trivial⟩

variable (f : Docket P) (mode : AssignedSetoff.Reading)
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
local notation "R" => resolves f mode
theorem split105 (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) :
    (∃ r z, F r ∧ R r z ∧ ∀ u, F u → ∃ w, R u w ∧
      ∃ y v, certified (closing f) k xs z y ∧ certified (closing f) k xs w v ∧
        ∀ p, amount p y.sheet = amount p v.sheet) ↔
      robust f mode (fun _ => some ()) a.journal rows vs edge rules ids js = some true ∧
      ∀ p, robust f mode (fun z => view (closing f) k xs z p)
        a.journal rows vs edge rules ids js = some true := by
  simp only [← agreement]
  exact all105 f mode ds policy vs edge rules (view (closing f) k xs) h ids js ci cj
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
