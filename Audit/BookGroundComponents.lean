import Audit.BookGroundRead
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

def allowed (xs : Idx) (v : Nat) :=
  (L) xs ≤ v ∧ v ≤ (Upper) xs ∧ allow xs v

def feasible := ∃ n, printed d mark n ∧ ∀ xs, allow xs (n xs)

def commonAt (xs : Idx) (a : Nat) :=
  ∀ ys, Joined (Link) xs ys → allowed d allow ys a

theorem components :
    feasible d mark allow ↔ ∀ xs, ∃ a, commonAt d mark allow xs a := by
  constructor
  · rintro ⟨n,h,q⟩ xs
    obtain ⟨bounds,keep⟩ := (printed_exact ..).mp h
    refine ⟨n xs,?_⟩
    intro ys path
    rw [joined_equal _ _ keep path]
    exact ⟨(bounds ys).1,(bounds ys).2,q ys⟩
  intro h
  let n := fun xs => Classical.choose (h xs)
  have ok := fun xs => Classical.choose_spec (h xs)
  have eq {xs ys : Idx} (path : Joined (Link) xs ys) :
      commonAt d mark allow xs = commonAt d mark allow ys := by
    funext a
    apply propext
    exact ⟨fun g zs u => g zs (.step path u),fun g zs u => g zs (.step (.reverse path) u)⟩
  have stable (xs ys) (e : Link xs ys) : n xs = n ys := by
    have same := eq (.direct e)
    have choose_same (p q : Nat → Prop) (h : ∃ v, p v) (g : ∃ v, q v)
        (e : p = q) : Classical.choose h = Classical.choose g := by cases e; rfl
    exact choose_same _ _ (h xs) (h ys) same
  have bounds (xs : Idx) : allowed d allow xs (n xs) := ok xs xs (.self xs)
  exact ⟨n,(printed_exact ..).mpr ⟨fun xs => ⟨(bounds xs).1,(bounds xs).2.1⟩,stable⟩,
    fun xs => (bounds xs).2.2⟩

theorem valueAt (xs : Idx) (v : Nat) :
    (∃ n, printed d mark n ∧ (∀ ys, allow ys (n ys)) ∧ n xs = v) ↔
      feasible d mark allow ∧ commonAt d mark allow xs v := by
  constructor
  · rintro ⟨n,ok,a,rfl⟩
    obtain ⟨bounds,keep⟩ := (printed_exact ..).mp ok
    refine ⟨⟨n,ok,a⟩,?_⟩
    intro ys path
    rw [joined_equal _ _ keep path]
    exact ⟨(bounds ys).1,(bounds ys).2,a ys⟩
  rintro ⟨⟨n,h,q⟩,ok⟩
  obtain ⟨bounds,keep⟩ := (printed_exact ..).mp h
  letI (ys : Idx) : Decidable (Joined (Link) xs ys) := Classical.propDecidable _
  let m := fun ys => if Joined (Link) xs ys then v else n ys
  have pass (ys) : allowed d allow ys (m ys) := by
    dsimp only [m]; split
    · exact ok ys (by assumption)
    exact ⟨(bounds ys).1,(bounds ys).2,q ys⟩
  refine ⟨m,(printed_exact ..).mpr ⟨fun i => ⟨(pass i).1,(pass i).2.1⟩,?_⟩,
    fun i => (pass i).2.2,if_pos (.self xs)⟩
  intro i j e
  have t : Joined (Link) xs i ↔ Joined (Link) xs j :=
    ⟨fun g => .step g (.direct e),fun g => .step g (.reverse (.direct e))⟩
  simp only [m,t,keep i j e]
end Obligations.Audit.BookGround
