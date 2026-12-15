import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowDiagnosis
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
namespace Round
namespace Agenda
namespace Funds
namespace Flow
variable (f : File P) (mode : AssignedSetoff.Reading) {V : Type} (view : State P → Option V)
variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P) (vs : I → Input P)
  (edge : I → I → Bool) (rules : J → Constraint)
local notation "F" => fits ds policy vs edge rules
local notation "R" => resolves f mode
local notation "A" => available f mode view ds policy vs edge rules
local notation "M" => model f mode ds policy vs edge rules view
def meaning : Diagnosis → Prop
  | .impossible => ¬ ∃ r, F r
  | .gap => (∃ r, F r) ∧ ¬ A
  | .varies => (∃ r, F r) ∧ A ∧ varies f mode view ds policy vs edge rules
  | .determined => (∃ r, F r) ∧ A ∧ JointlyRealizable M

theorem classify105 [DecidableEq V] (h : filed ds policy vs) (ids : List I) (js : List J)
    (ci : ∀ i, i ∈ ids) (cj : ∀ j, j ∈ js) (d : Diagnosis) :
    diagnose f mode view a.journal rows vs edge rules ids js = some d ↔
      meaning f mode view ds policy vs edge rules d := by
  have ok : OrderAudit.ready a.journal rows vs ids = true := by
    simp [OrderAudit.ready,read_filed ds policy vs h]
  have ord : audit a.journal rows vs edge rules ids js = some true ↔ ∃ r, F r :=
    finite105 _ _ _ _ _ h _ _ ci cj
  let test := fun w => (view w).isSome
  have whole : universal f mode test a.journal rows vs edge rules ids js = true ↔ A := by
    rw [universal105 _ _ _ _ _ _ _ _ h ids js ci cj]
    have aux (w : State P) : test w = true ↔ ∃ v, view w = some v := by
      cases e : view w <;> simp [test,e]
    simp only [everywhere,supported,available,aux]
    exact forall_congr' fun _ => forall_congr' fun _ => exists_congr fun _ =>
      ⟨fun ⟨r,v,e⟩ => ⟨v,r,e⟩,fun ⟨v,r,e⟩ => ⟨r,v,e⟩⟩
  have modelOk := robust105 f mode ds policy vs edge rules view h ids js ci cj
  cases o : audit a.journal rows vs edge rules ids js with
  | none => simp [audit,ok] at o
  | some b =>
    cases b with
    | false =>
      have no : ¬ ∃ r, F r := fun h => by have k := ord.mpr h; simp [o] at k
      cases d <;> simp [diagnose,o,meaning,no]
    | true =>
      have pres := ord.mp o
      cases g : universal f mode test a.journal rows vs edge rules ids js with
      | false =>
        have gap : ¬ A := by simp [g] at whole; exact whole
        dsimp only [test] at g
        cases d <;> simp [diagnose,o,g,meaning,pres,gap]
      | true =>
        have all := whole.mp g
        have div := divergence f mode view ds policy vs edge rules pres all
        dsimp only [test] at g
        cases m : robust f mode view a.journal rows vs edge rules ids js with
        | none => simp [robust,checkBoth,audit,ok] at m
        | some b =>
          cases b <;> cases d <;> simp [diagnose,o,g,m,meaning,pres,all,← div,← modelOk]
end Flow
end Funds
end Agenda
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
