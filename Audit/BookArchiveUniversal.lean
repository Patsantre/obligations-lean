import Audit.BookArchiveBridge
import Audit.BookVersionsFlexible
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

open Versions
variable (a : Archive P) (Bank : Type) [DecidableEq Bank] (profile : Profile)
abbrev Plan := {s : Source P profile // Produced Bank s ∧ FromArchive a s}

theorem preservedOrigin {s t : Source P r} (old : FromArchive a s) (h : Preserved s t) :
    FromArchive a t := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Events.recorded,h.payments,h.date,h.day,h.posted]
    exact old.payment
  · rw [h.bank]; exact old.bank
  · unfold courtKey
    rw [h.court]
    exact old.court
  rw [h.bank,h.observed]
  exact old.observed

variable (f : Policy P)
def follows (s t : Source P profile) :=
  reissued Bank s t ∧ Preserved s t ∧ t.penalty = decideAmount s.court (f (courtKey s)) ∧
  (t.penalty = s.penalty → t = s)

theorem assign (s : Plan a Bank profile) : ∃ t : Plan a Bank profile, follows Bank profile f s.val t.val := by
  obtain ⟨t,re,pr,v,eq⟩ := reissueAllowed _ s.property.1 _ (selection _ s.val.valid (f (courtKey s.val))).1
  have made : Produced Bank t := by
    obtain ⟨_,_,_,_,_,_,_,m⟩ := re
    exact m
  exact ⟨⟨t,made,preservedOrigin a s.property.2 pr⟩,re,pr,v,eq⟩

noncomputable def resolvePlan (s : Plan a Bank profile) := (assign a Bank profile f s).choose

theorem resolve_spec (s : Plan a Bank profile) :
    follows Bank profile f s.val (resolvePlan a Bank profile f s).val :=
  (assign a Bank profile f s).choose_spec

theorem repeated (s : Plan a Bank profile) :
    resolvePlan a Bank profile f (resolvePlan a Bank profile f s) = resolvePlan a Bank profile f s := by
  have x := resolve_spec a Bank profile f s
  have y := resolve_spec a Bank profile f (resolvePlan a Bank profile f s)
  apply Subtype.eq
  apply y.2.2.2
  rw [y.2.2.1,x.2.2.1]
  unfold courtKey
  rw [x.2.1.court]

variable (ds : I → Plan a Bank profile)
local notation "S" => (fun i => Subtype.val (ds i))
local notation "N" => (fun i => Subtype.val (resolvePlan a Bank profile f (ds i)))

theorem uniform105 :
    fullOutcome N (links (books S)) (historiesFrom (books S)) ∧
    settlement S (fun i => f (courtKey (ds i).val) = (ds i).val.penalty) N := by
  have frame (i) := (resolve_spec a Bank profile f (ds i)).2.1
  have agree (i) : (N i).penalty = decideAmount (N i).court (f (courtKey (N i))) := by
    rw [(resolve_spec a Bank profile f (ds i)).2.2.1]
    unfold courtKey
    rw [(frame i).court]
  have read (i) : FromArchive a (N i) := (resolvePlan a Bank profile f (ds i)).property.2
  have joint : Events.joint N := by
    apply (Events.archive_exact a _ read).mpr
    intro i j key _
    have id : courtKey (N i) = courtKey (N j) := key.1
    rw [agree i,agree j,id,same_court a _ read i j id]
  have law := ((Versions.linked105 _ _ _ ⟨_,Events.empty _⟩).mp joint).1
  constructor
  · rw [full_exact,Versions.linked105 _ _ _ ⟨_,Events.empty _⟩,ranges_frame S N _ _ frame]
    exact ⟨law,low_ranges _ _ _ (lower_shared _ (Events.facts a.journal _ (fun i => (ds i).property.2.payment)))⟩
  refine ⟨frame,?_,fun i => (resolve_spec a Bank profile f (ds i)).2.2.2,
    (simultaneous_revisions _).mpr law⟩
  intro i hi
  have p := resolve_spec a Bank profile f (ds i)
  apply p.2.2.2
  rw [p.2.2.1,hi]
  exact (selection _ (ds i).val.valid _).2 (ds i).val.allowed

theorem fixed_exact (fixed : I → Prop) :
    (∃ policy : Policy P, ∀ i, fixed i → resolvePlan a Bank profile policy (ds i) = ds i) ↔
      ∀ i j, fixed i → fixed j → courtKey (S i) = courtKey (S j) →
        (S i).penalty = (S j).penalty := by
  constructor
  · rintro ⟨policy,h⟩ i j fi fj key
    have chosen (k) := (resolve_spec a Bank profile policy (ds k)).2.2.1
    have x := chosen i
    have y := chosen j
    rw [h i fi,key,same_court a S (fun k => (ds k).property.2) i j key] at x
    rw [h j fj] at y
    exact x.trans y.symm
  intro agree
  let used := fun k => ∃ i, fixed i ∧ courtKey (S i) = k
  letI : ∀ k, Decidable (used k) := fun _ => Classical.propDecidable _
  let policy : Policy P := fun k => if h : used k then (S (Classical.choose h)).penalty else none
  refine ⟨policy,?_⟩
  intro i hi
  apply Subtype.eq
  apply (uniform105 a Bank profile policy ds).2.2.1 i
  have yes : used (courtKey (S i)) := ⟨i,hi,rfl⟩
  dsimp only [policy]
  rw [dif_pos yes]
  exact agree _ _ (Classical.choose_spec yes).1 hi (Classical.choose_spec yes).2

theorem common_exact (fixed : I → Prop) :
    solution S fixed (links (books S)) (historiesFrom (books S)) Bank ↔
      ∃ policy : Policy P, ∀ i, fixed i → resolvePlan a Bank profile policy (ds i) = ds i := by
  constructor
  · intro sol
    apply (fixed_exact a Bank profile ds fixed).mpr
    intro i j fi fj key
    have meet := ((solution_exact S fixed _ _ (fun k => (ds k).property.1)
      ⟨_,Events.empty _⟩).mp sol).1.1
    have anchor (s : Source P profile) (h : Produced Bank s) : anchored s := by
      obtain ⟨_,d,rfl⟩ := (direct_exact Bank s).mp h
      exact d.matched.anchor
    have eq : courtRef (S i) = courtRef (S j) := by
      apply Prod.ext
      · exact key
      change courtFacts (S i) = courtFacts (S j)
      rw [anchor _ (ds i).property.1,anchor _ (ds j).property.1,
        same_court a S (fun k => (ds k).property.2) i j key]
    obtain ⟨_,x,y⟩ := meet i j eq
    exact (x.2 fi).symm.trans (y.2 fj)
  rintro ⟨policy,h⟩
  obtain ⟨out,frame,_,same,joint⟩ := uniform105 a Bank profile policy ds
  exact ⟨_,⟨frame,fun i hi => congrArg Subtype.val (h i hi),same,joint⟩,
    fun i => (resolve_spec a Bank profile policy (ds i)).1,out⟩

theorem binding (s : Plan a Bank profile) (filed : s.val.court.terms.record ≠ none) :
    resolvePlan a Bank profile f s = s := by
  apply Subtype.eq
  have p := resolve_spec a Bank profile f s
  apply p.2.2.2
  apply Versions.filed_unique _ filed
  rw [← p.2.1.court]
  exact (resolvePlan a Bank profile f s).val.allowed

theorem sarbashUniform105 :
    ∃ resolve : Plan a Bank sarbash → Plan a Bank sarbash,
      (∀ s, follows Bank sarbash f s.val (resolve s).val) ∧
      (∀ s, resolve (resolve s) = resolve s) ∧
      (∀ s, s.val.court.terms.record ≠ none → resolve s = s) ∧
      ∀ (J : Type) (family : J → Plan a Bank sarbash),
        let original := fun j => (family j).val
        let result := fun j => (resolve (family j)).val
        fullOutcome result (links (books original)) (historiesFrom (books original)) ∧
        settlement original (fun j => f (courtKey (original j)) = (original j).penalty) result :=
  ⟨resolvePlan a Bank sarbash f,resolve_spec a Bank sarbash f,repeated a Bank sarbash f,
    binding a Bank sarbash f,fun _ family => uniform105 a Bank sarbash f family⟩

end Obligations.Audit.BookFill.ArchiveIntake
