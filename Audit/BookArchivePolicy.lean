import Audit.BookArchiveBatch
import Audit.BookUniversalStable
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
variable (a : Archive P) (reqs : I → Request P B) (profile : Profile)
variable (ok : ∀ i, (load a (reqs i) profile).isSome = true)
local notation "entry" => fun i => recover a (reqs i) profile (ok i)

local notation "S" => originals a reqs profile ok

local notation "T" => trials a reqs profile ok

theorem keep (f : Policy P) (i : I)
    (e : f (courtKey (S i)) = (S i).penalty) : applyPolicy T f i = S i := by
  let d := ((entry) i).file
  have key : courtKey (S i) = courtId d.packet.q := congrArg courtId d.matched.court
  rw [key] at e
  have eq : decideAmount d.packet.q (f (courtId d.packet.q)) = d.selected := by
    change f _ = d.start.penalty at e
    rw [e,d.matched.choice]
    exact (selection _ d.data.input.2.1 d.selected).2 d.permitted
  change d.atChoice _ (selection _ d.data.input.2.1 (f (courtId d.packet.q))).1 = d.atChoice _ d.permitted
  have same (x y) (hx : BookSanctions.allowed d.packet.q x) (hy : BookSanctions.allowed d.packet.q y)
      (g : x = y) : d.atChoice x hx = d.atChoice y hy := by cases g; rfl
  exact same _ _ _ _ eq

theorem preserve_exact : Events.joint S ↔ ∃ f : Policy P, applyPolicy T f = S := by
  constructor
  · intro test
    have same := (agreed _ _ _ _).mp test
    let used := fun k => ∃ i, courtKey (S i) = k
    letI : ∀ k, Decidable (used k) := fun _ => Classical.propDecidable _
    let f : Policy P := fun k => if h : used k then (S (Classical.choose h)).penalty else none
    refine ⟨f,funext (fun i => keep a reqs profile ok f i ?_)⟩
    have h : used (courtKey (S i)) := ⟨i,rfl⟩
    dsimp only [f]
    rw [dif_pos h]
    exact same _ _ (Classical.choose_spec h)
  rintro ⟨f,h⟩
  exact h ▸ Events.all_choices T f

variable (f : Policy P)
local notation "D" => fun i => Universal.before f (T i)
local notation "C" => Universal.collection D
local notation "H" => historiesFrom C
local notation "M" => simultaneous105 C (links C) H (ties (Universal.sources D))
local notation "Z" => Universal.restrict D H

theorem withGaps (u : Assessment (Point H → Lawsuits String P) Profile) (h : (M).admissible u) :
    Witness M u Z ∧ ∀ k : Point H, ∀ q : Paragraphs.Paragraph,
      Sales.Timed.accepted (query ((C) k.2) (u.history k) q) (reply ((C) k.2) ((Z) k) q) ∧
      ((∃ c, (M).gap u ⟨k,⟨(q,()),c⟩⟩) ↔ Universal.hasGap (query ((C) k.2) (u.history k) q)) := by
  refine ⟨all105 a reqs profile ok f u h,?_⟩
  intro k q
  refine ⟨?_,Universal.gap_at D u k q⟩
  have eq : u.history = localHistory H := h.2
  rw [eq]
  exact (Universal.answer_complete ((D) k.2) (localHistory H k)).2 q

end Obligations.Audit.BookFill.ArchiveIntake
