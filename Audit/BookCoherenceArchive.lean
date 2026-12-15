import Audit.BookCoherenceTests
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (d : Case Id Party r)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "F" => BookColumns.book R W
local notation "A" => fun xs => assess (stamp d.cut d.day xs) r
set_option maxHeartbeats 1500000
local notation "U" => index R (paragraph Tag.suit,())
local notation "M" => registry R (BookColumns.plan R W) (domain (histories d.cut d.day) r)
local notation "L" => fun xs => lo d.amount (summaryOf d.out d.cut d.day xs)

open BookCoherence
local notation "PlanD" => BookColumns.plan R W
local notation "ScopeD" => histories d.cut d.day

variable (n : Lawsuits Id Party → Nat)

noncomputable def archived (o : Full d.V) (h : common R F ((A) []) o)
    (xs : Lawsuits Id Party) (k : Slot R) : Option (Answer R F k) :=
  let _ : DecidableEq (Slot R) := Classical.typeDecidableEq _
  if e : U = k then some (e ▸ (show Answer R F U from n xs))
  else some (h k (every_slot d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows [] k)).choose

noncomputable def archiveSheet (o : Full d.V) (h : common R F ((A) []) o)
    (b : Assessment (Lawsuits Id Party) Unit) :=
  IdentityCompact.combine R F (setSurviving o (n b.history)) (archived d n o h b.history)

theorem archive_fit (o : Full d.V) (h : common R F ((A) []) o)
    (move : ∀ xs, common R F ((A) xs) (setSurviving o (n xs)))
    (b : Assessment (Lawsuits Id Party) Unit) (hb : (ScopeD) b) (i : Paragraph × Unit) :
    IdentityCompact.satisfies R F (assess b r) i (archiveSheet d n o h b) := by
  rw [show b = stamp d.cut d.day b.history from hb]
  let xs := b.history
  have one (k : Slot R) : ∃ v, archived d n o h xs k = some v ∧
      explains R F ((A) xs) (setSurviving o (n xs)) k v := by
    unfold archived
    dsimp only
    split
    · next e =>
      subst k
      obtain ⟨v,hv⟩ := move xs U
        (every_slot d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows xs U)
      have e := suit_value d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows xs _ v hv
      have same : (show Answer R F U from n xs) = v := Option.some.inj e
      rw [← same] at hv
      exact ⟨_,rfl,hv⟩
    next e =>
      have hit := h k (every_slot d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows [] k)
      exact ⟨_,rfl,move_explanation d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows
        d.fixed o _ [] xs k (Ne.symm e) _ hit.choose_spec⟩
  intro on
  obtain ⟨v,eq,w,ext⟩ := one (index R i)
  exact ⟨v,w,(IdentityCompact.split ..).mpr ⟨ext i rfl on,fun _ => eq⟩⟩

end Obligations.Audit.BookFill.Identity
