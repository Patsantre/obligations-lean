import Audit.BookGroundObstruction
namespace Obligations.Audit.BookGround
open BookFill BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (d : Case Id Party r)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "F" => BookColumns.book R W
local notation "AssessD" => fun xs => assess (stamp d.cut d.day xs) r
set_option maxHeartbeats 1500000
local notation "U" => index R (paragraph Tag.suit,())
local notation "M" => registry R (BookColumns.plan R W) (domain (histories d.cut d.day) r)
local notation "L" => fun xs => lo d.amount (summaryOf d.out d.cut d.day xs)

open BookCoherence
local notation "PlanD" => BookColumns.plan R W
local notation "ScopeD" => histories d.cut d.day

variable {T : Type} (mark : Assessment (Lawsuits Id Party) Unit → (BookSuretyPayment.Key ⊕ d.X) → T)
local notation "Upper" => fun xs => hi d.amount (summaryOf d.out d.cut d.day xs)
local notation "B" => stamp d.cut d.day
local notation "Doc" => docket d.out d.cut d.day d.amount


set_option maxRecDepth 8192
local notation "Sol" => fits R PlanD mark r ScopeD
local notation "Idx" => Lawsuits Id Party
local notation "K" => Sum.inl (β := d.X) BookSuretyPayment.Key.surviving
local notation "Link" => docketLink d mark

def reachable (xs : Idx) (v : Nat) :=
  ∃ w, fits R PlanD (byDocket d) r ScopeD w ∧
    publish R PlanD (byDocket d) r ScopeD w K (byDocket d ((B) xs) K) = some (some v)

theorem reachable_exact (xs : Idx) (v : Nat) :
    reachable d xs v ↔ (L) xs ≤ v ∧ v ≤ (Upper) xs := by
  constructor
  · rintro ⟨w,h,g⟩
    obtain ⟨n,s,q⟩ := read d (byDocket d) w h
    have e := Option.some.inj (Option.some.inj (g.symm.trans (q xs)))
    rw [e]
    exact s.1 xs
  intro valid
  have avail : feasible d (byDocket d) (fun _ _ => True) := by
    obtain ⟨_,w,h⟩ := one_archive105 d
    obtain ⟨n,s,_⟩ := read d (byDocket d) w h
    exact ⟨n,(printed_exact ..).mpr s,fun _ => trivial⟩
  have same (a b : Idx) (e : docketLink d (byDocket d) a b) :
      ((Doc) a).history = ((Doc) b).history := by
    rcases e with g|g
    · exact Option.some.inj g
    exact congrArg Assessment.history g
  have hit : commonAt d (byDocket d) (fun _ _ => True) xs v := by
    intro ys path
    have e := joined_equal _ (fun a => ((Doc) a).history) same path
    change ((Doc) xs).history = ((Doc) ys).history at e
    change min ((Doc) ys).history.collectible ((Doc) ys).history.lower ≤ v ∧
      v ≤ min ((Doc) ys).history.collectible (((Doc) ys).history.upper + ((Doc) ys).history.concurrent) ∧ True
    rw [← e]
    exact ⟨valid.1,valid.2,trivial⟩
  obtain ⟨n,⟨w,g,q⟩,_,eq⟩ := (valueAt d (byDocket d) (fun _ _ => True) xs v).mpr ⟨avail,hit⟩
  exact ⟨w,g,by rw [← eq]; exact q xs⟩

def explicitGap (xs : Idx) :=
  (M).gap ((AssessD) xs) ⟨(paragraph Tag.suit,()),()⟩

theorem gap_exact (xs : Idx) :
    explicitGap d xs ↔ ∃ x y, reachable d xs x ∧ reachable d xs y ∧ x ≠ y := by
  have on := BookFill.active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows
    (paragraph Tag.suit) ((B) xs)
  simp only [reachable_exact]
  change ((W).active (paragraph Tag.suit,()) ((B) xs) = true ∧
    SuretyConsistency.filingModel.gap ((Doc) xs) ()) ↔ _
  rw [and_iff_right on]
  exact Iff.rfl
end Obligations.Audit.BookGround
