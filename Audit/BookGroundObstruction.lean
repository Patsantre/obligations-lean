import Audit.BookGroundComponents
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
variable (allow : Lawsuits Id Party → Nat → Prop)

def obstruction (xs : Idx) (ys : List Idx) :=
  ys.length ≤ (Upper) xs - (L) xs + 1 ∧
  (∀ zs ∈ ys, Joined (Link) xs zs) ∧
  ∀ v, (L) xs ≤ v → v ≤ (Upper) xs → ∃ zs ∈ ys, ¬ allowed d allow zs v

theorem finite_block (xs : Idx) :
    (¬ ∃ v, commonAt d mark allow xs v) ↔ ∃ ys, obstruction d mark allow xs ys := by
  constructor
  · intro no
    have reject (v : Nat) : ∃ zs, Joined (Link) xs zs ∧ ¬ allowed d allow zs v := by
      apply Classical.byContradiction
      intro bad
      exact no ⟨v,fun zs h => Classical.byContradiction fun g => bad ⟨zs,h,g⟩⟩
    have aux (n : Nat) : ∃ ys : List Idx, ys.length = n ∧
        (∀ zs ∈ ys, Joined (Link) xs zs) ∧
        ∀ v, (L) xs ≤ v → v < (L) xs + n → ∃ zs ∈ ys, ¬ allowed d allow zs v := by
      induction n with
      | zero => exact ⟨[],rfl,by simp,fun _ _ _ => by omega⟩
      | succ n ih =>
        obtain ⟨ys,e,m,g⟩ := ih
        obtain ⟨zs,h,q⟩ := reject ((L) xs + n)
        refine ⟨zs :: ys,by simp [e],List.forall_mem_cons.mpr ⟨h,m⟩,?_⟩
        intro v lo hi
        by_cases eq : v = (L) xs + n
        · exact ⟨zs,.head _,eq.symm ▸ q⟩
        obtain ⟨i,k,t⟩ := g v lo (by omega)
        exact ⟨i,.tail _ k,t⟩
    obtain ⟨ys,e,m,g⟩ := aux ((Upper) xs - (L) xs + 1)
    exact ⟨ys,Nat.le_of_eq e,m,fun v lo hi => g v lo (by omega)⟩
  rintro ⟨ys,_,m,q⟩ ⟨v,hit⟩
  have one := hit xs (.self xs)
  obtain ⟨z,e,h⟩ := q v one.1 one.2.1
  exact h (hit z (m z e))

theorem failure105 :
    ¬ feasible d mark allow ↔ ∃ xs ys, obstruction d mark allow xs ys := by
  rw [components]
  constructor
  · intro no
    apply Classical.byContradiction
    intro bad
    exact no fun xs => Classical.byContradiction fun h => bad ⟨xs,(finite_block ..).mp h⟩
  rintro ⟨xs,h⟩ all
  exact (finite_block ..).mpr h (all xs)
end Obligations.Audit.BookGround
