import Audit.BookGroundPrint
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

theorem read (w : World R PlanD T) (ok : Sol w) :
    ∃ n : Idx → Nat, selection d mark n ∧
      ∀ xs, publish R PlanD mark r ScopeD w K (mark ((B) xs) K) = some (some (n xs)) := by
  have one (xs : Idx) : ∃ v : Nat, (L) xs ≤ v ∧ v ≤ (Upper) xs ∧
      pick R PlanD mark r w ((B) xs) U = some v ∧
      publish R PlanD mark r ScopeD w K (mark ((B) xs) K) = some (some v) := by
    have on := BookFill.active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows
      (paragraph Tag.suit) ((B) xs)
    obtain ⟨v,e,wv,_⟩ := ok ((B) xs) rfl (paragraph Tag.suit,()) on
    change Nat at v
    have bounds := (BookChronology.range d.cut d.day d.amount (summaryOf d.out d.cut d.day xs) v).mp wv
    exact ⟨v,bounds.1,bounds.2,e,(publish_exact _ _ _ _ _ _ ok _ _ _).mpr
      ⟨(B) xs,rfl,rfl,(paragraph Tag.suit,()),on,v,e,rfl⟩⟩
  let n := fun xs => (one xs).choose
  have hit := fun xs => (one xs).choose_spec
  refine ⟨n,⟨fun xs => ⟨(hit xs).1,(hit xs).2.1⟩,?_⟩,fun xs => (hit xs).2.2.2⟩
  rintro xs ys (sameTag|sameInput)
  · have eq := congrArg (publish R PlanD mark r ScopeD w K) sameTag
    exact Option.some.inj (Option.some.inj ((hit xs).2.2.2.symm.trans (eq.trans (hit ys).2.2.2)))
  have eq : pick R PlanD mark r w ((B) xs) U = pick R PlanD mark r w ((B) ys) U :=
    congrArg (fun t : Label R PlanD T (.inr U) => w ⟨.inr U,t⟩) sameInput
  exact Option.some.inj ((hit xs).2.2.1.symm.trans (eq.trans (hit ys).2.2.1))

theorem printed_exact (n : Idx → Nat) : printed d mark n ↔ selection d mark n := by
  refine ⟨?_,print d mark n⟩
  rintro ⟨w,ok,h⟩
  obtain ⟨m,s,g⟩ := read d mark w ok
  have eq : n = m := funext fun xs => Option.some.inj (Option.some.inj ((h xs).symm.trans (g xs)))
  exact eq.symm ▸ s
end Obligations.Audit.BookGround
